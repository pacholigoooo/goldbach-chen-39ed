"""Floating parameter search. Only the joint outward certificate proves a row."""

import argparse
from fractions import Fraction as Q
from math import factorial, log

import numpy as np

from MixedBuchstabCertificate import OUTPUT_SCALE, RHO_MESH, UNIT, certify, dickman_lower

D = .49998
E = 1.781072418


def tail(c, cap):
    step = .00025
    starts = np.arange(c, 1, step)
    grid_mass = np.log(np.minimum(starts+step, 1)/starts)
    size = 1 << (2*len(starts)).bit_length()
    kernel = np.fft.rfft(grid_mass, n=size)
    coeff = np.ones_like(kernel)
    total = 0.
    for j in range(1, 36):
        real = np.fft.irfft(coeff*kernel, n=size)
        cutoff = max(0, int((1-(j+1)*c)/step)+1)
        if j >= cap:
            total += np.sum(real[:cutoff])/factorial(j)
        real[len(starts):] = 0
        coeff = np.fft.rfft(real, n=size)
    return total


def inverse_coeff(a, c):
    rho,_ = dickman_lower()
    d = (D/2-c)/a
    stop = int(d*RHO_MESH)
    xs = np.arange(stop+1)/RHO_MESH
    integral = np.trapezoid((d-xs)*np.array(rho[:stop+1])/OUTPUT_SCALE, xs)
    k1 = min(2*E*c/(D-2*(a+c)), E**2*c/(a*integral))
    k2 = 2*E**2*a*c/(D/2-c)**2
    return k1+k2


def ordinary(a,c,L,base,marks,bad,beta):
    x = np.linspace(a,L,181)
    y = np.linspace(L,1/3,181)
    one = np.trapezoid(np.log((1-x-L)/L)/(x*(1-x)),x)
    none = np.trapezoid(np.log((1-2*y)/y)/(y*(1-y)),y)
    reverse = E*a/(D-4*c)
    triple = reverse*(one+2*none+max(0,1-a-3*L)**3/(36*a*L**3))
    terminal = 2*reverse*log((1-beta)/beta)
    return base - marks - triple - bad - terminal


def search(c,cap,beta,grid,show=()):
    aq = [Q(i,1000) for i in range(50,127,1) if (Q(i,1000)*grid).denominator==1]
    keep = {int(a*grid):None for a in aq}
    certify(c,grid,Q(24999,50000),max(aq),keep=keep)
    raw_tail = tail(float(c),cap)
    top = []
    for aq1 in aq:
        ai = int(aq1*grid)
        a = float(aq1)
        U, lower = keep[ai]
        base = lower[int(D*grid)]/UNIT
        bad = raw_tail*inverse_coeff(a,float(c))
        indices = np.arange(ai, int(.326*grid))
        levels = int(D*grid)-indices-1
        marks = np.r_[0, np.cumsum(U[levels]/(2*UNIT)*np.log1p(1/indices))]
        for cut in range(261,326):
            L = cut/1000
            debit = marks[int(L*grid+.0000001)-ai]
            score = ordinary(a,float(c),L,base,debit,bad,beta)
            top.append((score,a,L,base,debit,bad))
    top.sort(reverse=True)
    for probe in show:
        best = next(row for row in top if abs(row[1]-float(probe))<1e-8)
        print('fixed a, approximate ordinary optimum',*(round(v,8) for v in best),flush=True)
    for allowed in (.065,.090,.100,.105):
        best = next(row for row in top if row[1]>=allowed)
        print('search c cap beta a>=',float(c),cap,beta,allowed,'score a L base mark bad',
              *(round(v,8) for v in best),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--c',nargs='+',type=Q,required=True)
    cli.add_argument('--grid',type=int,default=2000)
    cli.add_argument('--cap',type=int,default=11)
    cli.add_argument('--beta',type=float,default=.5)
    cli.add_argument('--show',type=Q,nargs='*',default=[])
    args=cli.parse_args()
    for c in args.c:
        search(c,args.cap,args.beta,args.grid,args.show)
