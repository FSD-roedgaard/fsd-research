from itertools import combinations
from search_faces import concepts, faces, solve

assert len(concepts) == 10
print("Trace masks on face 15:", sorted({word & 15 for word in concepts}))
assert all(len({word & face for word in concepts}) == 9 for face in faces)
results = [solve(group) for k in range(1, 6) for group in combinations(faces, k)]
feasible = [sum(len(r["faces"]) == k and r["witness"] is not None for r in results) for k in range(1, 6)]
assert feasible == [5,10,10,0,0]
assert sum(r['nodes'] for r in results) == 8536
assert not all(r['witness'] is not None for r in results if len(r['faces']) == 4)
print('31 face collections; feasible by size: 5, 10, 10, 0, 0; 8536 nodes.')
