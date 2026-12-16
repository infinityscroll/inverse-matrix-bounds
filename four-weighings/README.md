# Four generic weighings and the ternary four-cube

This AI-assisted computational note accompanies the [main paper](../README.md). See the [product question](PRODUCT.md) for the role of the four-dimensional case.

## Result

Write Q = {−1,0,1}⁴ and call a nonempty multiset with sum zero an atom if no proper nonempty submultiset has sum zero. Then **D(Q) = m(4) = 30**. Every length-30 atom is equivalent under signed coordinate permutations and reordering to one of two multisets. Both are circuits. Their multiplicity profiles are (4,5,6,7,8) and (2,5,6,8,9).

More explicitly, let A(t) have rows

    −1   0   1  −1   t
    −1   1   0   1  −1
    −1   1  −1   0   1
    −1  −1   1   1   1

For t = 1 the signed maximal minors are (7,8,6,4,5), and for t = 0 they are (6,9,8,2,5). Both vectors are positive with gcd one. Each spans the kernel since a maximal minor is nonzero. Taking these numbers of copies of the respective columns therefore gives an atom. This proves the lower bound without computation.

**No length-30 atom has a multiplicity equal to one.** The maximum length with such a multiplicity is 29, attained by two six-site orbits. With exactly five sites and rank four it is 28. One unit circuit, in the encoding below, has columns 0,5,73,69,24 and coefficients 1,10,8,6,3.

## Replay

From this directory run

    sh verify.sh

This requires Python 3.10 or later and a C++20 compiler with signed overflow trapping. It regenerates the starting records from the alphabet, rebuilds the enumerator, and compares all logs byte for byte. No external packages, input lists or prior bounds are needed. The [replay transcript](replay.log) contains the numerical checks. A separate [circuit enumeration](circuits.py) checks all 658,008 choices of five out of 40 unoriented directions by the Leibniz formula for determinants. It counts 192 choices of each extremal profile and confirms the unit-circuit optimum. The full proof uses [bases.py](bases.py) and [expand.cpp](expand.cpp). The independent circuit count is supplementary.

Encode x by 40 + x₁ + 3x₂ + 9x₃ + 27x₄. The zero vector has index 40 and negation sends i to 80−i. The zero vector forms an atom by itself. No other atom can contain it.

## 1. Pair contraction

If two occurrences a,b in an atom of length at least three have a+b in Q, then a+b is nonzero. Replace them by z = a+b. The result is an atom, since any proper nonempty zero sum would lift back to one by replacing z by a,b when necessary. We may distinguish occurrences throughout.

Call an atom terminal when no two occurrences have sum in Q. The graph on the 80 nonzero vectors joins distinct vectors when some coordinate of both is the same nonzero sign. This is exactly the condition that their sum is outside Q. A repeated nonzero vector never contracts with itself. Therefore every terminal support is contained in a maximal clique. Include the opposite pairs separately as starting atoms of length two.

## 2. Exhausting terminal atoms

The recursive clique search keeps a clique R, a set P of allowable new common neighbors and a set X of previously processed common neighbors. It emits R exactly when P and X are empty. For a pivot u in P ∪ X, every maximal extension avoiding X must select a member of P outside the open neighborhood of u. Otherwise u could be added. This includes the possibility of selecting u itself. For each such selected vertex the next call intersects both neighbor sets with its neighborhood. Moving the selected vertex from P to X after the call prevents duplicates. Starting with P equal to the entire graph gives 256 maximal cliques. Applying all 384 signed coordinate permutations partitions them into seven orbits.

If a linear functional is nonnegative on a clique, no atom uses any vector where the functional is positive. The code repeatedly uses any such integer functional with entries between −4 and 4. Failure to find one simply leaves the remaining set unchanged.

| Clique size | Orbit size | Remaining sites | Atoms on representative | Largest length |
|---:|---:|---:|---:|---:|
| 27 | 8 | 0 | 0 | — |
| 21 | 64 | 0 | 0 | — |
| 21 | 32 | 0 | 0 | — |
| 17 | 48 | 4 | 1 | 4 |
| 14 | 64 | 14 | 43 | 25 |
| 14 | 32 | 14 | 64 | 18 |
| 12 | 8 | 12 | 51 | 8 |

To check the last two columns, append one coordinate equation at a time to the nonnegative integer multiplicity vectors. Initially all standard basis vectors generate the monoid. Let M be the current monoid, G a finite generating set of nonzero elements and r the next integer linear functional. For each x,y in G of strictly opposite r-signs, consider t = x+y. Adjoin t unless G already contains a g ≤ t coordinatewise with r(g) in the closed interval between 0 and r(t). Repeat until a full pass makes no change.

Here is a proof of the completion test. At closure every element h of M has a representation by G in which all r-values lie on the same side of zero. Prove this by induction on the sum of the coordinates of h, allowing the empty representation for zero. Take a representation minimizing the sum of the absolute r-values. If it has opposite terms x,y, closure supplies g for t = x+y. The difference t−g is in M because M is the intersection of the nonnegative lattice with the homogeneous equations already imposed. It has smaller coordinate sum than h, so it has a representation without cancellation. Together with g this costs exactly |r(t)|, strictly less than |r(x)|+|r(y)|, a contradiction. Thus the members of G with r-value zero generate the new monoid. Keep just its coordinatewise minimal nonzero generators. Indeed any nonminimal generator splits into a smaller generator and a nonnegative solution, and every indecomposable element belongs to any generating set. This proves the induction. Termination in these finite runs is directly observed. In general each new entry has no predecessor in its sign class smaller in both the multiplicity coordinates and the absolute r-value, so Dickson's lemma also gives termination.

In particular **every terminal atom has length at most 25**. The 159 representative records plus the four opposite-pair types give [163 starting records](seeds.txt) before removing duplicates. Starting records from different maximal cliques can be equivalent.

## 3. Expanding and certifying the upper bound

Given an atom W and a selected occurrence z, write U = W minus that occurrence. For each unordered pair of nonzero vectors a,b with a+b = z, the new multiset U plus a,b is an atom if and only if U has no submultiset of sum −a. A proper nonempty zero sum using neither or both would contradict minimality of W. One using just b can be complemented to one using just a. The test treats occurrences as distinct even when they share a vector value.

The subset solver groups equal vectors. If the residual target is v and the current vector u occurs m times, it tries the integers 0 ≤ k ≤ m for which v−ku lies between the coordinatewise lower and upper bounds from the remaining groups. A group's lower contribution is min(0,mu) in each coordinate and the upper contribution is max(0,mu). This loses no feasible choice. When no groups remain only the zero target succeeds.

For speed, fix the weight w(x) equal to the number of nonzero coordinates. The contraction key is

    25 w(a+b) + 5 min(w(a), w(b)) + max(w(a), w(b))

when the sum lies in Q and 1000 otherwise. Only expand a split if its key is minimal among all pairs of the proposed child. The program tests the pairs in U and those connecting a or b to U, retaining all ties. Equal vectors cannot contract. Every nonterminal atom has some minimal-key contraction, and this key is unchanged by the symmetry group. Consequently expansion of a representative of its contracted atom produces a representative of its orbit.

For canonicalization, count nonzero occurrences in each coordinate, sort these four totals, and among all signed permutations achieving this order choose the lexicographically least sorted index word. A group transform permutes the eligible images, so this representative is invariant and belongs to the orbit. The hash set compares the entire word. Zero bytes in the word are stored with their lengths.

By induction, the union of starting atoms of length k and retained expansions from length k−1 gives exactly all orbits at length k. The last levels are

| Length | 25 | 26 | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Orbits | 82 | 49 | 16 | 10 | 2 | 2 | 0 |

A hypothetical longer atom could successively contract down to length 31, since no terminal atom reaches 26. The empty level at 31 therefore proves the upper bound for **all** support sizes and lengths. The 590,718 orbits on the nonzero alphabet have support at most 12. The [complete level log](expand.log) gives support counts and every representative at lengths 28 through 30.

## Lower dimensions

[small.py](small.py) applies the same proof to the first d coordinates with d = 1, 2, 3. It uses no quotient under symmetry, no face reduction, no contraction key and no subset pruning. After generating every maximal clique of the induced graph, it computes all terminal atoms and then tries all splits, building the entire set of possible subset sums by doubling. The [small-order log](small.log) gives the full length distributions, multiplicity profiles, and explicit unit circuits of length 2, 4 and 10. The terminal length is zero by convention when no such atom on the nonzero alphabet exists.

## Prior art

[Kozlov and Vu, §§3–4](https://www.cs.cmu.edu/afs/cs/academic/class/15859-s05/www/lecture-notes/coins.pdf#page=8) establish the correspondence between generic weighing and irreducible relations and state the value 30 for the primitive generator maximum. Their upper bound for arbitrary atoms is a separate inequality. [OEIS A280432](https://oeis.org/A280432) already displays 30 for the unrestricted problem. [Kvant, May–June 2025, p. 42](https://kvant.mccme.ru/pdf/2025/2025-05-06.pdf#page=44) cites that entry in a related weighing problem. [Knop's public example](https://math.stackexchange.com/a/4450259) gives the multiplicities 2,5,6,8,9. The literature search did not locate a complete earlier enumerator for the full four-cube or the classification of its extremizers. No claim of priority follows from this search. The numerical value is already in circulation.
