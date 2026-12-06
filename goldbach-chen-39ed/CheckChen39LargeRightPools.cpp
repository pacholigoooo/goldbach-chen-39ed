// Certify a fixed stock of true Chen right pairs in four compatible rows.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using integer = std::uint64_t;
constexpr integer modulus = 1050;
constexpr integer low = 10000000;
constexpr std::array<int, 4> rows{347, 353, 647, 653};
constexpr std::size_t block_size = 131072;

std::vector<int> primes_through(integer limit) {
    std::vector<bool> prime(limit+1, true);
    std::vector<int> list;
    for (integer p=2; p<=limit; ++p) {
        if (!prime[p]) continue;
        list.push_back(static_cast<int>(p));
        if (p<=limit/p)
            for (integer m=p*p; m<=limit; m+=p) prime[m]=false;
    }
    return list;
}

int inverse(int value, int p) {
    std::int64_t a=value, b=p, x=1, y=0;
    while (b) {
        const auto q=a/b, r=a-q*b, z=x-q*y;
        a=b; b=r; x=y; y=z;
    }
    if (a!=1) throw std::runtime_error("noninvertible slope");
    return static_cast<int>((x%p+p)%p);
}

struct cuts { int p; std::array<int,4> root; };

std::vector<cuts> get_cuts(int row, int forced, int free_shift, const std::vector<int>& primes) {
    std::vector<cuts> result;
    const std::array<int,4> base{row, row+6, (row+forced)/5, row+free_shift};
    const std::array<int,4> step{1050,1050,210,1050};
    for (int p:primes) {
        if (modulus%p==0) {
            for (int a:base) if (a%p==0) throw std::runtime_error("fixed divisor");
            continue;
        }
        cuts c{p,{}};
        for (int i=0;i<4;++i)
            c.root[i]=static_cast<int>((p-static_cast<integer>(base[i]%p)*inverse(step[i]%p,p)%p)%p);
        result.push_back(c);
    }
    return result;
}

bool is_prime(integer n, const std::vector<int>& primes) {
    if (n<2) return false;
    for (int p:primes) {
        if (static_cast<integer>(p)*p>n) break;
        if (n%p==0) return false;
    }
    return true;
}

bool at_most_two(integer n, const std::vector<int>& primes) {
    for (int p:primes) {
        if (static_cast<integer>(p)*p>n) break;
        if (n%p==0) return is_prime(n/p,primes);
    }
    return true;
}

void check_row(int row, std::size_t wanted, integer high, const std::vector<int>& primes, bool trial) {
    const int forced = row%5==2 ? 8 : 2, other = 10-forced;
    const auto table=get_cuts(row,forced,other,primes);
    const integer first_j=(low-row+modulus-1)/modulus, last_j=(high-row)/modulus;
    std::vector<integer> stock;
    for (integer start=first_j; start<=last_j && stock.size()<wanted; start+=block_size) {
        const auto len=static_cast<std::size_t>(std::min<integer>(block_size,last_j-start+1));
        std::vector<unsigned char> good(len,1);
        std::vector<int> first_factor(len,0);
        for (const auto& c:table) {
            const int residue=static_cast<int>(start%c.p);
            for (int i=0;i<3;++i)
                for (std::size_t j=(c.root[i]+c.p-residue)%c.p;j<len;j+=c.p) good[j]=0;
            for (std::size_t j=(c.root[3]+c.p-residue)%c.p;j<len;j+=c.p)
                if (first_factor[j]==0) first_factor[j]=c.p;
        }
        for (std::size_t j=0;j<len && stock.size()<wanted;++j) {
            if (!good[j]) continue;
            const integer q=row+modulus*(start+j), f=first_factor[j];
            if (f && !is_prime((q+other)/f,primes)) continue;
            stock.push_back(q);
        }
    }
    if (stock.size()!=wanted) throw std::runtime_error("insufficient stock in scan");
    if (trial) {
        for (integer q:stock)
            if (!is_prime(q,primes) || !is_prime(q+6,primes) ||
                !at_most_two(q+2,primes) || !at_most_two(q+8,primes))
                throw std::runtime_error("independent trial division disagrees");
    }
    integer hash=14695981039346656037ull;
    for (integer q:stock) hash=(hash^q)*1099511628211ull;
    std::cout<<"row "<<row<<": "<<stock.size()<<" fixed rights, first "<<stock.front()
             <<", last "<<stock.back()<<", checksum "<<hash<<std::endl;
}

int main(int argc,char** argv) {
    if (argc<3 || argc>4) return 2;
    const auto wanted=std::stoull(argv[1]), high=std::stoull(argv[2]);
    const bool trial=argc==4 && std::string(argv[3])=="--trial";
    if ((argc==4 && !trial) || wanted==0 || wanted>=low/10 || high<=low || high>1000000000000ull) return 2;
    integer root=static_cast<integer>(std::sqrt(static_cast<double>(high+8)));
    while ((root+1)*(root+1)<=high+8) ++root;
    while (root*root>high+8) --root;
    if (low/5<=root) return 2;
    const auto primes=primes_through(root);
    for (int b=4;b<1050;b+=6) {
        bool compatible=false;
        for (int q:rows)
            compatible |= std::gcd((b-q)*(b-q+2),1050)==1;
        if (!compatible) throw std::runtime_error("uncovered target row");
    }
    for (int row:rows) check_row(row,wanted,high,primes,trial);
    std::cout<<"All 175 target rows are covered; independent trial pass "<<trial<<std::endl;
}
