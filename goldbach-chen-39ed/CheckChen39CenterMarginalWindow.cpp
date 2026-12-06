// Exact signed convolution for the physical p, q and q+6 marginal lower bound.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

constexpr int nttPrime = 998244353;
int modpow(int x, int e) {
    int64_t y = 1, b = x;
    while (e) {
        if (e & 1) y = y * b % nttPrime;
        b = b * b % nttPrime;
        e /= 2;
    }
    return int(y);
}

void ntt(vector<int>& a, bool inverse) {
    const int n = int(a.size());
    for (int i=1, j=0; i<n; ++i) {
        int t=n/2;
        while (j & t) { j ^= t; t/=2; }
        j ^= t;
        if (i<j) swap(a[i],a[j]);
    }
    for (int len=2; len<=n; len*=2) {
        const int root = modpow(3, inverse ? (nttPrime-1)-(nttPrime-1)/len : (nttPrime-1)/len);
        int64_t w=1;
        vector<int> twiddle(len/2);
        for (int& t:twiddle) { t=int(w); w=w*root%nttPrime; }
        for (int first=0; first<n; first+=len) {
            for (int j=0; j<len/2; ++j) {
                const int u=a[first+j], v=int(int64_t(twiddle[j])*a[first+j+len/2]%nttPrime);
                a[first+j]=u+v >= nttPrime ? u+v-nttPrime : u+v;
                a[first+j+len/2]=u<v ? u-v+nttPrime : u-v;
            }
        }
    }
    if (inverse) {
        const int inv=modpow(n,nttPrime-2);
        for (int& t:a) t=int(int64_t(t)*inv%nttPrime);
    }
}

int up(int n, int r) { return n+(r-n%6+6)%6; }
int down(int n, int r) { return n-(n%6-r+6)%6; }
struct Counts {
    int minimum=numeric_limits<int>::max(), first=0, nonpositive=0;
    int64_t sum=0;
    void add(int v, int n) {
        if (v<minimum) { minimum=v; first=n; }
        nonpositive += (v<=0);
        sum += v;
    }
};

int main(int argc,char** argv) {
    if (argc<3) { cerr<<"usage: center-window Xmin Xmax [additional integer cutoffs]\n"; return 1; }
    const int xmin=stoi(argv[1]), xmax=stoi(argv[2]);
    if (xmin<300 || xmax<xmin || xmax>50000000 || xmax>3*xmin/2)
        throw invalid_argument("choose comparable scales in the documented finite range");
    const int n0=up(xmin+xmin/2+1,4), n1=down(2*xmax,4);
    const int q0=up((xmax+2)/3,5), q1=down(2*xmin/3,5);
    const int p0=n0-q1, p1=n1-q0;
    const int np=(p1-p0)/6+1, nq=(q1-q0)/6+1;
    int size=1;
    while (size<np+nq-1) size*=2;
    if (size>(1<<23) || nq>=nttPrime/2) throw length_error("NTT/unique signed decoding limit");
    const int maxnum=max(p1+2,q1+8);
    vector<int> least(maxnum+1), primes;
    vector<unsigned char> omega(maxnum+1);
    for (int i=2; i<=maxnum; ++i) {
        if (!least[i]) { least[i]=i; primes.push_back(i); }
        omega[i]=omega[i/least[i]]+1;
        for (int r:primes) {
            if (r>least[i] || r>maxnum/i) break;
            least[i*r]=r;
        }
    }
    vector<int> left(size), prefix(np+1), signs(nq), rough(nq);
    vector<int> levels{1}; // Only a negative q can change the signed coefficient.
    for (int j=0;j<np;++j) {
        const int p=p0+6*j;
        left[j]=int(least[p]==p && omega[p+2]<=2);
        prefix[j+1]=prefix[j]+left[j];
    }
    ntt(left,false);
    for (int j=0;j<nq;++j) {
        const int q=q0+6*j;
        if (omega[q+2]>2 || omega[q+8]>2) continue;
        rough[j]=min(least[q],least[q+6]);
        signs[j]=int(least[q]==q)+int(least[q+6]==q+6)-1;
        if (signs[j]<0) levels.push_back(rough[j]);
    }
    sort(levels.begin(),levels.end());
    levels.erase(unique(levels.begin(),levels.end()),levels.end());
    map<int,pair<Counts,Counts>> cache;
    cout<<"# Xmin Xmax q0 q1 n0 n1 nTargets NTTsize\n"
        <<"# "<<xmin<<" "<<xmax<<" "<<q0<<" "<<q1<<" "<<n0<<" "<<n1<<" "<<(n1-n0)/6+1<<" "<<size<<"\n";
    cout<<"# Z\tminimum\tfirst_n\tnonpositive\tsigned_total\thard_min\thard_first\thard_nonpositive\thard_total\n";
    auto evaluate=[&](int z) {
        if (cache.count(z)) return cache.at(z);
        if (z>=q0 || z<1) throw invalid_argument("cutoff must lie below the physical window");
        vector<int> b(size);
        const int k0=(n0-p0-q0)/6, k1=(n1-p0-q0)/6;
        int64_t check=0;
        for (int j=0;j<nq;++j) {
            if (rough[j]<=z || !signs[j]) continue;
            b[j]=signs[j]<0 ? nttPrime-1 : 1;
            check+=int64_t(signs[j])*(prefix[min(np,k1-j+1)]-prefix[max(0,k0-j)]);
        }
        ntt(b,false);
        for (int k=0;k<size;++k) b[k]=int(int64_t(b[k])*left[k]%nttPrime);
        ntt(b,true);
        Counts all,hard;
        for (int k=k0;k<=k1;++k) {
            const int n=p0+q0+6*k, value=b[k]>nttPrime/2 ? b[k]-nttPrime : b[k];
            all.add(value,n);
            if (n%1050==16) hard.add(value,n);
        }
        if (all.sum!=check) throw runtime_error("swapped total disagrees");
        for (int n:{n0,n1,all.first,hard.first}) {
            if (!n) continue;
            int naive=0;
            for (int j=0;j<nq;++j) {
                const int p=n-q0-6*j;
                if (rough[j]>z && least[p]==p && omega[p+2]<=2) naive+=signs[j];
            }
            const int k=(n-p0-q0)/6;
            if ((naive+nttPrime)%nttPrime!=b[k]) throw runtime_error("worst row disagrees");
        }
        cout<<z<<"\t"<<all.minimum<<"\t"<<all.first<<"\t"<<all.nonpositive<<"\t"<<all.sum
            <<"\t"<<hard.minimum<<"\t"<<hard.first<<"\t"<<hard.nonpositive<<"\t"<<hard.sum<<endl;
        return cache.emplace(z,make_pair(all,hard)).first->second;
    };
    for (int i=3;i<argc;++i) evaluate(stoi(argv[i]));
    for (bool hard:{false,true}) {
        int lo=0,hi=int(levels.size());
        while (lo<hi) {
            int mid=lo+(hi-lo)/2;
            auto a=evaluate(levels[mid]);
            if ((hard?a.second:a.first).minimum>0) hi=mid; else lo=mid+1;
        }
        if (lo<int(levels.size())) {
            evaluate(levels[lo]);
            if (lo) evaluate(levels[lo]-1);
            cout<<"# first_positive "<<(hard?"hard ":"all ")<<levels[lo]<<endl;
        } else cout<<"# no_positive "<<(hard?"hard":"all")<<endl;
    }
}
