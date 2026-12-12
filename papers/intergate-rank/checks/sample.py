"""Check complete activation strings and actual spectra in a fixed sample."""
if not __debug__:
    raise SystemExit("Assertions required")
from random import Random
rnd = Random(122671)
runs = strings = feasible = 0
for k in range(9):
    for trial in range(64):
        m = [tuple(rnd.randrange(1 << i) for _ in range(2)) for i in range(k)]
        d = rnd.randrange(1 << k)
        aff = [(rnd.randrange(128), rnd.randrange(128)) for i in range(k)]
        raw_output = rnd.randrange(128)
        def span(lam):
            values = {0}
            for i, row in enumerate(m):
                if (lam >> i) & 1:
                    for v in row:
                        values |= {x ^ v for x in values}
            return values
        rank = len(span((1 << k)-1)).bit_length()-1
        total = expectation = 0
        for lam in range(1 << k):
            strings += 1
            space = span(lam)
            if (lam ^ d) in space:
                feasible += 1
                mass = (1 << k) // len(space)
                total += mass
                expectation += mass << lam.bit_count()
        assert total == 1 << k
        assert expectation**2 * 24**rank <= (1 << (4*k)) * 17**rank
        values = []
        for x in range(64):
            u = x | 64
            gates = 0
            for i in range(k):
                bits = [((l & u).bit_count() + (t & gates).bit_count()) % 2
                        for l,t in zip(aff[i], m[i])]
                gates |= (bits[0] & bits[1]) << i
            values.append(((d & gates).bit_count() + (raw_output & u).bit_count()) % 2)
        walsh = [1-2*v for v in values]
        for i in range(6):
            for j in range(64):
                if (j >> i) & 1:
                    b = j ^ (1 << i)
                    values[j] ^= values[b]
                    walsh[b], walsh[j] = walsh[b]+walsh[j], walsh[b]-walsh[j]
        degree = max((j.bit_count() for j,v in enumerate(values) if v),default=0)
        assert degree <= rank+2
        assert sum(map(abs,walsh))*(1 << k) <= 64*expectation
        runs += 1
print(runs, strings, feasible)
