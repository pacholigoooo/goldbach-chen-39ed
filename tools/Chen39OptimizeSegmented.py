"""Explore factor weights by positive quadrature. Certified checks are separate."""
from argparse import ArgumentParser
from math import factorial
import numpy as np


def radical_inverse(n, base):
    n = n.copy()
    result = np.zeros(len(n))
    scale = 1.0
    while n.max():
        scale /= base
        result += (n % base) * scale
        n //= base
    return result


def profiles(eta, edges, size):
    indices = np.arange(1, size + 1)
    uniforms = np.array([radical_inverse(indices, b) for b in (2, 3, 5, 7, 11)]).T
    all_shapes, all_masses = [], []
    for k in range(3, int(1/eta) + 1):
        side = 1 - k * eta
        if side <= 0:
            continue
        cuts = np.sort(uniforms[:, :k-1], axis=1)
        x = eta + side * np.diff(cuts, axis=1, prepend=0., append=1.)
        bins = np.sort(np.searchsorted(edges[1:], x), axis=1)
        radix = len(edges)
        codes = bins @ (radix ** np.arange(k))
        unique, inverse = np.unique(codes, return_inverse=True)
        mass = side**(k-1) / (factorial(k-1) * factorial(k) * size)
        mass *= np.bincount(inverse, weights=1 / np.prod(x, axis=1))
        hits = np.zeros((len(unique), radix-1))
        for j in range(radix-1):
            hits[:, j] = sum((unique // (radix**a) % radix == j) for a in range(k))
        all_shapes.append(hits)
        all_masses.append(mass)
    return np.vstack(all_shapes), np.concatenate(all_masses)


def optimize(price, shapes, mass):
    w = np.full(len(price), .2)
    for smooth in (2., 10., 50., 250., 1200., 6000., 30000., 150000.):
        barrier = .0003/smooth
        def value(w):
            if np.any(w<=0) or np.any(w>=1):
                return np.inf
            return price@w + mass@np.logaddexp(0.,smooth*(1.-shapes@w))/smooth - barrier*np.log(w*(1-w)).sum()
        for _ in range(80):
            y = np.clip(smooth * (1. - shapes@w),-80.,80.)
            logistic = 1./(1.+np.exp(-y))
            deriv = price - shapes.T@(mass*logistic) + barrier*(1./(1.-w)-1./w)
            curv = smooth*mass*logistic*(1.-logistic)
            hessian = shapes.T@(curv[:,None]*shapes) + np.diag(barrier*(1./w**2+1./(1.-w)**2))
            step = np.linalg.solve(hessian, deriv)
            decrement = deriv@step
            if decrement<1.e-15:
                break
            old = value(w)
            rate = 1.
            for _ in range(75):
                if value(w-rate*step) <= old-.01*rate*decrement:
                    w -= rate*step
                    break
                rate *= .5
            else:
                break
    return w


if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('eta', type=float, nargs='+')
    ap.add_argument('--size', type=int, default=2**18)
    ap.add_argument('--level', type=float, default=.49998)
    ap.add_argument('--step', type=float, default=.005)
    args=ap.parse_args()
    for eta in args.eta:
        edges = np.r_[eta, np.arange(np.floor((eta+1.e-9)/args.step)+1, np.floor(.35/args.step)+1)*args.step]
        shapes,mass=profiles(eta,edges,args.size)
        d=args.level
        assert (d-eta)/eta < 3 and 1<d/eta-1<3
        price=np.log(edges[1:]*(d-edges[:-1])/(edges[:-1]*(d-edges[1:])))
        w=optimize(price,shapes,mass)
        mark=price@w
        reverse=mass@np.maximum(0.,1.-shapes@w)
        print(f'eta={eta:.8f} net={np.log(d/eta-1)-mark-reverse:.8f} mark={mark:.8f} reverse={reverse:.8f}')
        print([(round(float(edges[j+1]),6),round(float(v),3)) for j,v in enumerate(w) if v>1.e-3],flush=True)
