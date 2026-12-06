#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr U wheel = 1050;
constexpr U block = 131072;

struct Prime {
    U p, inverse;
    double logp;
};

U power_mod(U a, U e, U p) {
    U b = 1;
    while (e) {
        if (e & 1) b = b*a % p;
        a = a*a % p;
        e >>= 1;
    }
    return b;
}

std::vector<Prime> sieve(U bound) {
    std::vector<bool> composite(bound+1);
    std::vector<Prime> primes;
    for (U p=2; p<=bound; ++p) {
        if (composite[p]) continue;
        for (U v=p*p; v<=bound; v+=p) composite[v] = true;
        primes.push_back({p, wheel%p ? power_mod(wheel%p,p-2,p) : 0, std::log(double(p))});
    }
    return primes;
}

struct Factorization {
    U residual, least;
    int omega = 0;
    bool squarefree = true;
    double square_sum = 0, log_product = 1;
    void insert(U p, double logp, bool need_logs) {
        least = std::min(least,p);
        ++omega;
        if (need_logs) {
            square_sum += logp*logp;
            log_product *= logp;
        }
    }
};

std::vector<Factorization> factor_row(U start, bool ascending, U count, bool need_logs,
                                      const std::vector<Prime>& primes) {
    std::vector<Factorization> values;
    values.reserve(count);
    for (U i=0; i<count; ++i) {
        U v = ascending ? start+wheel*i : start-wheel*i;
        values.push_back({v,v});
    }
    U maximum = ascending ? values.back().residual : start;
    for (const auto& [p,inverse,logp] : primes) {
        if (p*p > maximum) break;
        U i, step;
        if (inverse) {
            U residue = start%p;
            i = (ascending ? (p-residue)%p : residue)*inverse%p;
            step = p;
        } else {
            if (start%p) continue;
            i = 0;
            step = 1;
        }
        for (; i<count; i+=step) {
            auto& f = values[i];
            f.residual /= p;
            f.insert(p,logp,need_logs);
            if (f.residual%p == 0) f.squarefree = false;
            while (f.residual%p == 0) {
                f.residual /= p;
                f.insert(p,logp,need_logs);
            }
        }
    }
    for (auto& f : values) {
        if (f.residual>1) f.insert(f.residual,need_logs ? std::log(double(f.residual)) : 0,need_logs);
    }
    return values;
}

struct Totals {
    U size = 0, genuine = 0;
    std::array<U,8> ranks{};
    std::array<long double,8> weights{};
    void add(int k, long double w) {
        ++size;
        genuine += (k==2);
        ++ranks[std::min(k,7)];
        weights[std::min(k,7)] += w;
    }
};

// Evaluate the rank formula. All factor counts and group memberships are integral.
long double score(U q, const Factorization& f, const Factorization& t) {
    int k=f.omega+t.omega;
    if (k>=7) return 0;
    long double l=std::log((long double)q), m=l+std::log((long double)(q+6));
    long double a=l/m, b=1-a, beta=(10.L/3)*(a*a+b*b/2)-1;
    long double product=f.log_product*t.log_product/std::pow(m,k);
    long double squares=(f.square_sum+t.square_sum)/(m*m);
    switch (k) {
        case 2: return 1-5*std::pow(b-a,4)+4*std::pow(b-a,6);
        case 3: return -(10.L/3)*24*product*(squares-a*a-b*b/2)/beta;
        case 4: return -20*192*product*(squares-0.25L);
        case 5: return -1920*product/beta;
        case 6: return -92160*product;
        default: throw std::logic_error("center rank below two");
    }
}

void scan(U x, unsigned target_percent, const std::vector<Prime>& primes) {
    U n0=x*target_percent/100, n=n0-(n0+wheel-16)%wheel;
    if (!(x+x/2<n && n<=2*x)) throw std::logic_error("target window");
    U low=5*x/6+1, high=7*x/8, first=low+(647+wheel-low%wheel)%wheel;
    const std::array<double,8> exponents{0,.04,.075,.095,.1685,.234,.35,.48};
    std::array<long double,8> cut{};
    std::array<std::array<Totals,2>,8> totals{};
    for (size_t i=0;i<cut.size();++i) cut[i]=std::pow((long double)x,exponents[i]);
    for (U origin=first; origin<=high; origin+=wheel*block) {
        U count=std::min(block,(high-origin)/wheel+1);
        auto q=factor_row(origin,true,count,true,primes);
        auto t=factor_row(origin+6,true,count,true,primes);
        auto c2=factor_row(origin+2,true,count,false,primes);
        auto c8=factor_row(origin+8,true,count,false,primes);
        auto p=factor_row(n-origin,false,count,false,primes);
        auto cp=factor_row(n-origin+2,false,count,false,primes);
        for (U i=0;i<count;++i) {
            if (p[i].omega!=1 || cp[i].omega>2 || c2[i].omega>2 || c8[i].omega>2) continue;
            if (!q[i].squarefree || !t[i].squarefree) continue;
            U v=origin+wheel*i;
            int k=q[i].omega+t[i].omega;
            auto w=score(v,q[i],t[i]);
            if (k>2 && w>1e-10L) throw std::logic_error("positive score on false point");
            for (size_t j=0;j<cut.size();++j) {
                if (std::min(q[i].least,t[i].least)<=cut[j]) break;
                totals[j][0].add(k,w);
                if (q[i].omega==1 && t[i].omega<=2) totals[j][1].add(k,w);
            }
        }
    }
    for (size_t j=0;j<cut.size();++j) for (size_t arm=0;arm<2;++arm) {
        const auto& t=totals[j][arm];
        long double sum=0;
        for (auto w:t.weights) sum+=w;
        std::cout<<x<<'\t'<<n<<'\t'<<exponents[j]<<'\t'<<(arm?"q-prime_t-P2":"both-centers")
                 <<'\t'<<t.size<<'\t'<<t.genuine<<'\t'<<double(sum);
        for (int k=3;k<=7;++k) std::cout<<'\t'<<t.ranks[k];
        for (int k=3;k<=6;++k) std::cout<<'\t'<<double(-t.weights[k]);
        std::cout<<'\n';
    }
    std::cout.flush();
}

int main(int argc,char** argv) {
    if (argc<3) return 2;
    unsigned position=std::stoul(argv[1]);
    std::vector<U> scales;
    for (int i=2;i<argc;++i) scales.push_back(std::stoull(argv[i]));
    U xmax=*std::max_element(scales.begin(),scales.end());
    if (xmax<10000 || xmax>10000000000000ULL || position<151 || position>200) return 2;
    auto primes=sieve(U(std::sqrt((long double)(2*xmax+8)))+2);
    std::cout<<std::setprecision(12)<<"X\tn\talpha\tbank\tpoints\ttrue\tsumW"
                "\tk3\tk4\tk5\tk6\tk_ge7\tdebit3\tdebit4\tdebit5\tdebit6\n";
    for (auto x:scales) scan(x,position,primes);
}
