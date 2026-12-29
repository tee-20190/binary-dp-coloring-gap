"""Small checks of the binary gap argument. No asymptotic threshold is tested.

The first three rows are Fourier coefficients followed by joint violation
counts, in integer-mask order. They treat the ten-edge binary DP example,
a cubic perfect split, and a distinct-support unary 2-CNF. The next row
summarizes mixed Fourier energy on all normalized 3 by 3 sign arrays.
Three rows check all systematic affine systems (n,q)=(2,3),(3,3),(4,2),
using q output bits. Two rows test the quotient map calculation with one
or two forbidden classes, t output bits, (n,t)=(3,3),(4,2). Six rows check
the polynomial for all admissible M at k=16,17,23,32,47,64, with integer
scaling (M-1)^d. All inequalities are checked before aggregation.

The 687 changed ledger entries test data pinning. Separately, the 40
single-incidence polarity changes are invalid witnesses, tested for
actual noncoverage by both routes without accessing any ledger.
"""
import dp_a
import dp_b

DATA = [
    [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [2, 0, 0, -1, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 3, 1, 2, 2, 1, 3, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1],
    [512, 16, 96, 18432, 749568, 4727808],
    [512, 876, 1764, 753, 1373, 1139, 578, 558, 16],
    [4096, 7268, 14764, 6975, 16161, 10593, 4341, 2944, 64],
    [1024, 1199, 1711, 1941, 5509, 1792, 572, 75, 81],
    [175, 71344, 19012, 5031124, 1230180],
    [1695, 254880, 78480, 5088960, 629688720],
    [5, 25, 3146939829, 3157761525, 9609745365225979285, -2115915405],
    [5, 30, 115778710992, 124350369296, 12871984282379785732288, 74931607489],
    [6, 51, 31377487718603995, 31414665538504135, 948761320397984729773976827533327, -15047143400683934],
    [9, 99, 2534130753108468288158665, 2535395705767158588645321, 6234983140645722254908620620095756635128425046113, -978360450679439239153262],
    [12, 210, 76215793006287877455878743528992951314502, 76222719997173067864541684712098054182684, 5686309751052577696652565848219164673490753403782737704001742696887701242486811324, -11443742838296108674291522933949626026655],
    [17, 391, 73374363016331052627354800323719434489141599077370081605393, 73375829835559545374916499888377849311691331432603382740753, 5297233779233567094013640420538735478592094337119104518939452805597181733745113102186594105986665199970611519167558305, -4340072357040983341693895753387811992005372329153116931116],
]


def run():
    for route in (dp_a,dp_b):
        route.accept(DATA,route.derive())
    return ("DP PASS x2. 3 covers, 512 normalized arrays, 5632 affine spaces, "
            "1870 quotient tests, 54 polynomial tests.")


def negative():
    n=0
    for route in (dp_a,dp_b):
        reference=route.derive()
        route.accept(DATA,reference)
        for i,row in enumerate(DATA):
            for j in range(len(row)):
                bad=DATA[:]
                bad[i]=row[:]
                bad[i][j]+=1
                try:
                    route.accept(bad,reference)
                except ValueError:
                    n+=1
                else:
                    raise ArithmeticError("DP ledger change missed")
        if route.broken()!=40:
            raise ArithmeticError("invalid-cover rejection count")
    if n!=1374:
        raise ArithmeticError("pinning count")
    return ("DP controls PASS. 687 changed ledger entries, 1374 route rejections. "
            "40 invalid DP covers, 80 mathematical rejections.")


if __name__=="__main__":
    print(run())
    print(negative())

