"""Explore Wu's two Chen weights with a rough second center. Floats are diagnostic."""

import argparse
from fractions import Fraction as Q
from functools import cache
from math import exp
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "normal-sol"))
import Chen39SharedCenterCapCertificate as center
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower
from MixedBuchstabCertificate import INIT, MESH, UNIT, linear_table

D = float(center.D)
EULER = exp(float(np.euler_gamma))


def integral(fn, left, right, steps=180):
    if right <= left:
        return 0.0
    points = left + (np.arange(steps) + 0.5) * ((right - left) / steps)
    return float(np.sum(fn(points)) * ((right - left) / steps))


@cache
def tail(c, rank, mesh=6000):
    # An endpoint upper box on each free factor, followed by ordinary convolution.
    width = 1 / mesh
    starts = c + width * np.arange(int(np.ceil((1 - c) / width)))
    row = np.log1p(width / starts)
    power = np.array([1.0])
    total = 0.0
    for j in range(2, 36):
        end = int(np.floor((1 - j * c) / width)) + 1
        if end < 1:
            break
        length = len(power) + len(row) - 1
        size = 1 << (length - 1).bit_length()
        power = np.fft.irfft(np.fft.rfft(power, size) * np.fft.rfft(row, size), size)[:end] / (j - 1)
        if j >= rank:
            total += float(power.sum())
    return total


@cache
def area(b):
    rho, _ = dickman_lower()
    points = np.arange(len(rho)) / RHO_MESH
    values = np.asarray(rho, dtype=float) / OUTPUT_SCALE
    return integral(lambda x: (D / 2 - x) * np.interp(x / b, points, values), 0, D / 2, 1600)


def build_tables(c, mesh, hybrid=False):
    keep = {j: None for j in range(int(0.05 * mesh), int(0.14 * mesh) + 1)}
    center.certify_with_one_companion(Q(str(c)), mesh, center.D, Q(14, 100), keep, Q(0))
    high = np.stack([keep[j][0] for j in keep]) / UNIT
    low = np.stack([keep[j][1] for j in keep]) / UNIT
    def lookup(table, cut, level):
        row = np.rint(cut * mesh).astype(int) if isinstance(cut, np.ndarray) else round(cut * mesh)
        col = np.minimum(np.floor(level * mesh).astype(int), table.shape[1] - 1)
        return table[row - min(keep), col]
    if not hybrid:
        return lambda cut, level: lookup(high, cut, level), lambda cut, level: lookup(low, cut, level)
    certificate = center.hybrid_certificate
    original = certificate.certify
    certificate.certify = center.certify_with_one_companion
    try:
        result = certificate.preparation(Q(str(c))/2, mesh, (Q(str(c)), Q(0)))
    finally:
        certificate.certify = original
    _, hi_rows, lo_rows, _, _, _ = result
    hi_rows, lo_rows = np.asarray(hi_rows), np.asarray(lo_rows)
    fw = certificate.fw
    def enhanced(fine, other, op, cut, level):
        row = np.ceil((D - level)*fw.GRID).astype(int)
        col = np.rint(cut * fw.GRID).astype(int) - fw.FIRST_CUT
        return op(lookup(fine, cut, level), cut * other[row,col]/fw.UNITS)
    return (lambda cut, level: enhanced(high, hi_rows, np.minimum, cut, level),
            lambda cut, level: enhanced(low, lo_rows, np.maximum, cut, level))


@cache
def zheng_options(tag):
    # Check the extreme points of the piecewise affine constraints in Zheng §9.3.
    def admissible(b, d):
        safety = .0004
        total = b+d
        s_low = max(0, 4*total-23/12, 7*total-11/3)+safety
        s_high = min(11/6-3*total, d-tag-safety)-safety
        if s_low >= s_high or total >= 11/18-safety:
            return False
        for block in (7/18,.5,d-.003+.00025):
            s = min(block-.00025,d-.003)
            r = d-s
            if not (s > tag+safety and .49999-b-r > 4*b+r+safety
                    and 2*d/3 < block-safety and d+block < 1-safety
                    and (22*b+17*r+5*s)/9+block < 8/9-safety
                    and (40*b+34*r+10*s)/19+block < 16/19-safety
                    and r+1.5*(b+block) < 1-safety):
                return False
        return True
    options = []
    for b in np.arange(.02,.062,.001):
        for d in np.arange(.510,.437,-.00025):
            if admissible(b,d):
                options.append((b,d))
                break
    return options


def replace_initial(c,mesh):
    original = center.initial
    lower, upper = (row/INIT for row in linear_table())
    def linear(s):
        index = np.clip((s*MESH).astype(int),0,len(lower)-1)
        return np.where(s <= 2, 0, lower[index]), np.where(s <= 3,2*EULER/s,upper[index])
    tag = D - np.arange(int(D*mesh)+1)/mesh
    cells = []
    for i in range(36):
        sel = (tag < (i+1)/100+1e-10) & (tag >= i/100-1e-10)
        options = zheng_options((i+1)/100)
        if not options or not sel.any():
            continue
        cols = np.flatnonzero(sel)
        shallow = np.array([b for b,_ in options])[:,None]
        deep = np.array([d for _,d in options])[:,None] - tag[cols]
        f2,F2 = linear(shallow/c)
        cells.append((cols,deep,f2,F2))
    @cache
    def extra(j):
        hi = np.full(tag.shape, 1e4)
        lo = np.zeros(tag.shape)
        for cols,deep,f2,F2 in cells:
            f1,F1 = linear(deep*mesh/j)
            hi[cols] = np.minimum(hi[cols],np.min(F1*F2,axis=0))
            lo[cols] = np.maximum(lo[cols],np.max(f1*F2+F1*(f2-F2),axis=0))
        return np.maximum(UNIT,np.ceil(hi*UNIT).astype(np.int64)), np.minimum(UNIT,np.floor(lo*UNIT).astype(np.int64))
    def rewritten(k,j,ic,factorable,other=None):
        hi,lo = original(k,j,ic,factorable,other)
        high,low = extra(j)
        return np.minimum(hi,high[k]),np.maximum(lo,low[k])
    center.initial = rewritten
    return original


def include_zheng(c, high, low):
    lower, upper = (row/INIT for row in linear_table())
    def linear(s):
        index = np.minimum((s*MESH).astype(int), len(lower)-1)
        return np.where(s <= 2, 0, lower[index]), np.where(s <= 3, 2*EULER/s, upper[index])
    points = np.arange(.05,.351,.01)
    budgets = [(tag, zheng_options(tag)) for tag in points]
    def improved(cut, level, lower_bound):
        tag = D - level
        cuts = np.broadcast_to(cut, np.shape(level))
        output = np.array((low if lower_bound else high)(cut,level), copy=True)
        for bound, options in budgets:
            mask = (tag <= bound+1e-10) & ((tag > bound-.01+1e-10) | (bound==points[0]))
            if not np.any(mask) or not options:
                continue
            sel = tag[mask] if np.ndim(tag) else np.array([tag])
            left = cuts[mask] if cuts.ndim else np.array([cut])
            dd = np.array([d for _,d in options])[:,None]
            bb = np.array([b for b,_ in options])[:,None]
            f1,F1 = linear((dd-sel)/left)
            f2,F2 = linear(bb/c)
            if lower_bound:
                output[mask] = np.maximum(output[mask],np.max(f1*F2+F1*(f2-F2),axis=0))
            else:
                output[mask] = np.minimum(output[mask],np.min(F1*F2,axis=0))
        return output
    return lambda cut,level: improved(cut,level,False), lambda cut,level: improved(cut,level,True)


def budget(k, k2, y1, y2, c, upper, lower):
    cutoff = min(D - 2 * k, k + y2 - 0.00001)
    if not (k < k2 < y2 < y1 < 1/3 and y2 > 1/4 and 3*y1+k > 1
            and 2*y1+y2+k2 > 1 and cutoff > 2*k2):
        return None

    base = float(lower(k, D))
    g1 = integral(lambda t: k * upper(t, D-t) / t**2, k, k2)
    g2 = integral(lambda t: upper(k, D-t) / t, k, y1)
    g3 = integral(lambda t: upper(k, D-t) / t, k, y2)
    amid = k+k2
    g4 = integral(lambda t: lower(k, D-t)/t * np.log((t-k)/k), 2*k, amid)
    g4 += integral(lambda t: lower(k, D-t)/t * np.log(k2/(t-k2)), amid, 2*k2)
    def double(t, top):
        return lower(k, D-t)/t * np.log(top*(t-k)/(k*(t-top)))
    g5 = integral(lambda t: double(t, t-k2), amid, 2*k2)
    g5 += integral(lambda t: double(t, k2), 2*k2, cutoff)

    def triple(t, second):
        return np.log((1-t-second)/second)/(t*(1-t))
    triples = 2*integral(lambda t: triple(t, t), y1, 1/3)
    triples += 2*integral(lambda t: triple(t, t), y2, 1/3)
    triples += integral(lambda t: triple(t, y1), k, y1)
    triples += integral(lambda t: triple(t, y2), k2, y2)
    four = integral(lambda t: np.log(t/k)*np.log(k2/t)**2/(2*t*t), k, k2)
    four += integral(lambda t: (1/k-(1+np.log(t/k))/t)*np.log((cutoff-t)/k2)/t, k, k2)
    # omega <= 4/7 when the cofactor argument is at least 7/4.
    if min((1-4*k2)/k2, (1-cutoff-2*k2)/k2) < 1.75:
        return None
    switch = 2*EULER*k/(D-2*c)*(triples+4*four/7)
    positive = base+(g4+g5-g1-g2-g3-switch)/4
    coefficient = EULER**2*k*c*sum(1/area(t) for t in (k,k2,y2,y1))/4
    return positive, coefficient, positive-coefficient*tail(c, 10), positive-coefficient*tail(c, 11)


def single_budget(a,c,upper,lower):
    y = (1-a)/3
    tagged = integral(lambda t: upper(a,D-t)/t,a,y,2048)/2
    triple1 = integral(lambda t: np.log((1-t-y)/y)/(t*(1-t)),a,y,1024)
    triple0 = integral(lambda t: np.log((1-2*t)/t)/(t*(1-t)),y,1/3,1024)
    switched = EULER*a/(D-2*c)*(triple1+2*triple0)
    base = float(lower(a,D))
    net = base-tagged-switched
    rate = EULER**2*a*c/2*(1/area(a)+1/area(y))
    return base,tagged,switched,net,rate,net-rate*tail(c,10),net-rate*tail(c,11)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=float, nargs="+", default=[.008,.010,.012])
    parser.add_argument("--mesh", type=int, default=2000)
    parser.add_argument("--low", type=float, default=.060)
    parser.add_argument("--high", type=float, default=.106)
    parser.add_argument("--hybrid", action="store_true")
    parser.add_argument("--zheng", action="store_true")
    parser.add_argument("--propagate", action="store_true")
    parser.add_argument("--selected", action="store_true")
    parser.add_argument("--single", type=float)
    args = parser.parse_args()
    if args.mesh < 1:
        parser.error("--mesh must be positive")
    if args.hybrid:
        forward = center.hybrid_certificate.fw
        forward.select_fine_mesh()
        if args.mesh % forward.GRID:
            parser.error(f"--hybrid requires --mesh to be a multiple of {forward.GRID}")
    for c in args.c:
        original = replace_initial(c,args.mesh) if args.propagate else center.initial
        try:
            high, low = build_tables(c, args.mesh, args.hybrid)
        finally:
            center.initial = original
        if args.zheng:
            high, low = include_zheng(c, high, low)
        if args.single:
            print('c',c,'single a',args.single,'base mark switched net rate P9 P10',
                  single_budget(args.single,c,high,low),flush=True)
            continue
        if args.selected:
            print('c',c,'selected k=.072, k2=.116, y1=.32483, y2=.256',
                  budget(.072,.116,.32483,.256,c,high,low),flush=True)
            continue
        records = []
        for k in np.arange(args.low,args.high+.0001,.002):
            for k2 in np.arange(k+.004,.131,.004):
                for y1 in np.arange((1-k)/3+.0005,.332,.005):
                    for y2 in np.arange(.256,.303,.006):
                        row = budget(k,k2,y1,y2,c,high,low)
                        if row is not None:
                            records.append((row[2], *[round(float(x),5) for x in (k,k2,y1,y2)], *row))
        for record in sorted(records, reverse=True)[:3]:
            print('c', c, 'margin9 k k2 y1 y2 base rate margin9 margin10', *record, flush=True)


if __name__ == '__main__':
    main()
