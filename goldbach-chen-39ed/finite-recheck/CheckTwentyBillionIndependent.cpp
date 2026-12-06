#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {
using U64 = std::uint64_t;
using U32 = std::uint32_t;
using Byte = std::uint8_t;
constexpr U64 max_top = 20'000'000'000ULL, seed_max = 2'000'000;
constexpr U64 left_segment = 1 << 18, words_per_group = 4096;

std::vector<U32> prime_list(U64 limit) {
    std::vector<bool> composite(limit+1);
    std::vector<U32> primes;
    for (U64 r=2; r<=limit; ++r) {
        if (composite[r]) continue;
        primes.push_back(static_cast<U32>(r));
        for (U64 v=r*r; v<=limit; v+=r) composite[v]=true;
    }
    return primes;
}

std::vector<U32> make_seeds(U64 limit) {
    std::vector<Byte> omega(limit+9);
    for (U64 r=2; r<omega.size(); ++r) {
        if (omega[r]) continue;
        for (U64 power=r; power<omega.size(); power*=r) {
            for (U64 v=power; v<omega.size(); v+=power) ++omega[v];
        }
    }
    std::vector<U32> seeds;
    for (U64 q=5; q<=limit; q+=6) {
        if (omega[q]==1 && omega[q+6]==1 && omega[q+2]<=2 && omega[q+8]<=2)
            seeds.push_back(static_cast<U32>(q));
    }
    return seeds;
}

// Locate an actual multiple rather than inverting 6 modulo the prime.
U64 first_offset(U64 first, U64 lower, U64 r) {
    U64 m=(lower+r-1)/r*r;
    while (m%6 != first%6) m+=r;
    return (m-first)/6;
}

template<class F> void parallel_blocks(U64 count, unsigned jobs, F function) {
    std::atomic<U64> next{0};
    std::vector<std::jthread> threads;
    for (unsigned thread=0;thread<jobs;++thread) {
        threads.emplace_back([&] {
            for (;;) {
                const U64 index=next.fetch_add(1, std::memory_order_relaxed);
                if (index>=count) break;
                function(index);
            }
        });
    }
}

std::vector<U64> make_left(U64 top, const std::vector<U32>& primes, unsigned jobs) {
    const U64 fields=(top+6-5)/6+1;
    std::vector<U64> bitmap((fields+63)/64+1);
    parallel_blocks((fields+left_segment-1)/left_segment,jobs,[&](U64 segment) {
        const U64 start=segment*left_segment, size=std::min(left_segment,fields-start);
        const U64 first=6*start+5, last=first+6*(size-1);
        std::vector<Byte> center(size,1), omega(size);
        std::vector<U64> remaining(size);
        for (U64 i=0;i<size;++i) remaining[i]=first+6*i+2;
        for (const U64 r:primes) {
            if (r*r>last) break;
            if (r<5) continue;
            for (U64 i=first_offset(first,std::max(first,r*r),r);i<size;i+=r) center[i]=0;
        }
        // For every surviving candidate, repeatedly divide p+2 by the actual prime.
        // All remaining factors after sqrt(last+2) consist of at most one prime.
        for (const U64 r:primes) {
            if (r*r>last+2) break;
            if (r<5) continue;
            for (U64 i=first_offset(first+2,first+2,r);i<size;i+=r) {
                if (!center[i] || omega[i]>2) continue;
                U64 m=remaining[i];
                do { m/=r; ++omega[i]; } while (omega[i]<=2 && m%r==0);
                remaining[i]=m;
            }
        }
        for (U64 j=0;j<size;j+=64) {
            U64 word=0;
            for (U64 i=j;i<std::min(j+64,size);++i) {
                if (center[i] && omega[i]+(remaining[i]>1)<=2) word|=U64{1}<<(i-j);
            }
            bitmap[(start+j)/64]=word;
        }
    });
    return bitmap;
}

U64 shifted(const std::vector<U64>& left, U64 group_bit, U64 shift) {
    if (group_bit<shift) {
        const U64 diff=shift-group_bit;
        return diff<64 ? left[0]<<diff : 0;
    }
    const U64 i=group_bit-shift, pos=i/64, bit=i%64;
    if (bit==0) return left[pos];
    return (left[pos]>>bit)|(left[pos+1]<<(64-bit));
}

bool chen_at(const std::vector<U64>& left,U64 p) {
    return p>=5 && p%6==5 && ((left[((p-5)/6)/64]>>(((p-5)/6)%64))&1);
}

unsigned omega_trial(U64 m,const std::vector<U32>& primes) {
    unsigned count=0;
    for (const U64 r:primes) {
        if (r*r>m) break;
        while (m%r==0) { m/=r; ++count; }
    }
    return count+(m>1);
}

bool chen_trial(U64 m,const std::vector<U32>& primes) {
    return m>=2 && omega_trial(m,primes)==1 && omega_trial(m+2,primes)<=2;
}

struct Extremum { U64 seed=0, target=0; };
struct Summary {
    std::array<U64,4> counts{};
    std::array<Extremum,3> maxima{};
    std::vector<U64> residual;
};

Summary target_group(U64 group, U64 targets, const std::vector<U32>& seeds,
                     const std::vector<U64>& left, const std::vector<U32>& primes) {
    const U64 first_word=group*words_per_group;
    const U64 length=std::min(words_per_group,(targets+63)/64-first_word);
    // Each target is either zero, exactly one, exactly two, or finished.
    std::vector<U64> zero(length,~U64{0}), one(length), two(length), active(length);
    std::iota(active.begin(),active.end(),0);
    const U64 bits=std::min(64*length, targets-64*first_word);
    if (bits%64) zero.back()=(U64{1}<<(bits%64))-1;
    U64 todo=length;
    Summary result;
    result.counts[3]=bits;
    for (const U64 q:seeds) {
        if (!todo) break;
        const U64 shift=(q+1)/6;
        U64 next=0;
        for (U64 a=0;a<todo;++a) {
            const U64 j=active[a], base=64*(first_word+j);
            const U64 hits=shifted(left,base,shift);
            const U64 first=zero[j]&hits, second=one[j]&hits, third=two[j]&hits;
            const std::array<U64,3> advanced{first,second,third};
            for (unsigned k=0;k<3;++k) {
                if (advanced[k] && q>result.maxima[k].seed)
                    result.maxima[k]={q,6*(base+std::countr_zero(advanced[k]))+4};
            }
            zero[j]^=first;
            one[j]=(one[j]^second)|first;
            two[j]=(two[j]^third)|second;
            if (zero[j]|one[j]|two[j]) active[next++]=j;
        }
        todo=next;
    }
    for (U64 a=0;a<todo;++a) {
        const U64 j=active[a];
        U64 pending=zero[j]|one[j]|two[j];
        while (pending) {
            const U64 idx=64*(first_word+j)+std::countr_zero(pending), n=6*idx+4;
            result.residual.push_back(n);
            // Complete each non-saturated target over every physical endpoint.
            unsigned count=0;
            for (U64 q=5;q+5<=n && count<3;q+=6) {
                if (chen_at(left,q) && chen_at(left,q+6) && chen_at(left,n-q)) ++count;
            }
            if (count<3 && chen_trial(n-3,primes) && chen_trial(n+3,primes)) ++count;
            --result.counts[3]; ++result.counts[count];
            pending&=pending-1;
        }
    }
    return result;
}
}

int main(int argc,char** argv) {
    try {
        const U64 top=argc>1 ? std::stoull(argv[1]):max_top;
        const unsigned jobs=argc>2 ? static_cast<unsigned>(std::stoul(argv[2])):2;
        if (argc>3 || top<4 || top>max_top || jobs<1 || jobs>4) throw std::runtime_error("invalid bounds");
        U64 root=1; while ((root+1)*(root+1)<=top+8) ++root;
        const auto primes=prime_list(root), seeds=make_seeds(std::min(top,seed_max));
        const auto left=make_left(top,primes,jobs);
        const U64 targets=(top-4)/6+1;
        std::vector<Summary> groups((targets+64*words_per_group-1)/(64*words_per_group));
        parallel_blocks(groups.size(),jobs,[&](U64 i) { groups[i]=target_group(i,targets,seeds,left,primes); });
        Summary full;
        for (const auto& g:groups) {
            for (unsigned k=0;k<4;++k) full.counts[k]+=g.counts[k];
            for (unsigned k=0;k<3;++k) if (g.maxima[k].seed>full.maxima[k].seed) full.maxima[k]=g.maxima[k];
            full.residual.insert(full.residual.end(),g.residual.begin(),g.residual.end());
        }
        if (std::accumulate(full.counts.begin(),full.counts.end(),U64{0})!=targets) throw std::runtime_error("partition failed");
        std::cout<<"{\"top\":"<<top<<",\"targets\":"<<targets<<",\"seed_count\":"<<seeds.size()<<",\"groups\":"<<groups.size()<<",\"capped_counts\":[";
        for (unsigned k=0;k<4;++k) std::cout<<(k?",":"")<<full.counts[k];
        std::cout<<"],\"small_seed_extrema\":[";
        for (unsigned k=0;k<3;++k) {
            const auto [qmax,n]=full.maxima[k];
            std::cout<<(k?",":"")<<"{\"k\":"<<k+1<<",\"q\":"<<qmax<<",\"n\":"<<n<<",\"first_seeds\":[";
            unsigned found=0;
            for (const U64 q:seeds) {
                if (q+5>n || found>=k+1) break;
                if (chen_trial(n-q,primes)) { std::cout<<(found?",":"")<<q; ++found; if (found==k+1 && q!=qmax) throw std::runtime_error("extremum failed trial division"); }
            }
            if (qmax && found!=k+1) throw std::runtime_error("missing extremal witness");
            std::cout<<"]}";
        }
        std::cout<<"],\"residual_targets\":[";
        for (U64 i=0;i<full.residual.size();++i) std::cout<<(i?",":"")<<full.residual[i];
        std::cout<<"]}\n";
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
