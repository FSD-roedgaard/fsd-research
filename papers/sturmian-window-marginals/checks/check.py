from fractions import Fraction as Q

cases = 0
for size in range(1, 21):
    fractions = sorted({Q(a,b) for b in range(1, size+1) for a in range(b+1)})
    for left, right in zip(fractions, fractions[1:]):
        b, d = left.denominator, right.denominator
        slope = Q(left.numerator + right.numerator, b+d)
        indices = [0] + sorted(range(1, size+1), key=lambda j: 1 - ((j*slope) % 1)) + [0]
        variation = sum(abs(i-j) for i,j in zip(indices, indices[1:]))
        s = min(b,d)
        assert variation == 2*s*(size+1-s)
        cases += 1
# Dropping the word-support hypothesis: iid fair bits versus equal fair bits.
assert Q(1,4) != Q(1,2)
print(f'{cases} Farey chambers through window size 20. Equal site means can differ in joint law on all binary words.')
