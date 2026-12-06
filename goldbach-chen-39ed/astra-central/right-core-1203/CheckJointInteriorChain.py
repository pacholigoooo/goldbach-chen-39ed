"""Combine an actual interior prime divisor in each of the two exceptional ranks."""

import argparse
import json
from pathlib import Path

from CheckInteriorBase import FORWARD,score
from ClippedCompanionAngles import HERE, angles, band_set, reflow


NINE_FEE = 101021480751290601728790504737454


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('gap_table',type=Path)
    parser.add_argument('--generate',type=int,metavar='END_IN_UNITS_OF_1_4000')
    parser.add_argument('--witness',type=Path)
    parser.add_argument('--grid',type=int,choices=tuple(FORWARD),default=40000)
    parser.add_argument('--original-band',action='store_true')
    args = parser.parse_args()
    if args.generate is not None:
        end = args.generate
        assert 18 < end <= 80
        gap = {'mesh':4000,'units':10**18,'end':end,'mass':angles(10,band_set(18,end))}
        args.gap_table.write_text(json.dumps(gap,separators=(',',':'))+'\n',encoding='utf-8')
    else:
        gap = json.loads(args.gap_table.read_bytes())
        if 'rows' in gap:
            gap = {'mesh':gap['mesh'],'units':gap['units'],'end':gap['low_end'],
                   'mass':gap['rows']['missing_interior']}
    assert gap['mesh']==4000 and gap['units']==10**18 and 18<gap['end']<=80
    data = json.loads((HERE/'ClippedInteriorAngles.json').read_bytes())
    data['low_end'] = gap['end']
    data['rows']['missing_interior'] = gap['mass']
    budget = score(args.grid,args.original_band)
    fee = reflow(data,2,args.witness,budget)
    total = fee + NINE_FEE
    upper = -(-total//10**24)
    print('nine cutoff .005, ten cutoff',gap['end'],'/4000; upper fee /1e36',total,
          'joint net lower /1e12',budget-upper,flush=True)


if __name__ == '__main__':
    main()
