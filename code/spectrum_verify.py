"""Stress DP Sections 3 and 7 on every nonempty E in the 3-bit cube.
Rows 0..7 group E by size. Entries give count, sums of multiplicities
of walks returning to E at lengths 2,3,5,7,9 (starting at zero with steps
in E), count of false length-2 replacements and length-9 sum weighted
by support mask. Rows 8..15 give unnormalized even moments through degree
12 for 1..8 independent signs. The last eight rows give support count,
sizes of 2E,3E,4E, minimal-growth |X+E| and |X| (ties by mask),
|X+4E|, span size, maximal packing count and sum of number of centres,
failures with the wrong centre domain, and mask-weighted packing count.
"""
import spectrum_a
import spectrum_b

DATA = [
    [8, 1, 8, 8, 8, 8, 0, 255],
    [28, 28, 224, 896, 3584, 14336, 0, 913920],
    [56, 189, 1176, 10248, 91896, 826728, 0, 79055865],
    [70, 560, 3136, 44800, 695296, 11038720, 0, 1407436800],
    [56, 875, 4984, 114520, 2780344, 68772760, 28, 10960658625],
    [28, 756, 4704, 163968, 5881344, 211642368, 0, 40476602880],
    [8, 343, 2408, 117656, 5764808, 282475256, 0, 63027291495],
    [1, 64, 512, 32768, 2097152, 134217728, 0, 34225520640],
    [2, 2, 2, 2, 2, 2],
    [8, 32, 128, 512, 2048, 8192],
    [24, 168, 1464, 13128, 118104, 1062888],
    [64, 640, 8704, 133120, 2105344, 33587200],
    [160, 2080, 38560, 846880, 20121760, 493595680],
    [384, 6144, 144384, 4153344, 133545984, 4555014144],
    [896, 17024, 484736, 17273984, 704149376, 31122863744],
    [2048, 45056, 1507328, 64126976, 3173777408, 173207453696],
    [8, 8, 8, 8, 8, 8, 8, 15, 8, 8, 0, 255],
    [28, 56, 56, 56, 56, 56, 56, 98, 56, 56, 0, 3570],
    [56, 224, 224, 224, 224, 168, 224, 336, 224, 224, 0, 21420],
    [70, 448, 504, 504, 448, 280, 504, 532, 280, 504, 224, 35700],
    [56, 448, 448, 448, 448, 280, 448, 448, 448, 448, 0, 71400],
    [28, 224, 224, 224, 224, 168, 224, 224, 224, 224, 0, 42840],
    [8, 64, 64, 64, 64, 56, 64, 64, 64, 64, 0, 14280],
    [1, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 2040],
]


def run():
    for route in (spectrum_a,spectrum_b):
        route.accept(DATA,route.derive())
    return ("Spectrum PASS x2. 255 cube supports, 1275 walk counts, "
            "48 even moments, 1312 maximal translate packings.")


def negative():
    n=0
    for route in (spectrum_a,spectrum_b):
        exact=route.derive()
        route.accept(DATA,exact)
        for i,row in enumerate(DATA):
            for j in range(len(row)):
                altered=[a[:] for a in DATA]
                altered[i][j]+=1
                try:
                    route.accept(altered,exact)
                except ValueError:
                    n+=1
                else:
                    raise ArithmeticError("spectrum ledger change missed")
        if route.broken()!=(28,224):
            raise ArithmeticError("faulty alternatives escaped")
    if n!=416:
        raise ArithmeticError("wrong spectrum control count")
    return ("Spectrum controls PASS. 208 changed entries, 416 rejections. "
            "28 failures of j=2 and 224 failures with centres restricted "
            "to Y instead of 3Y.")


if __name__=="__main__":
    print(run())
    print(negative())

