# Small exhaustive checks for the level count

The two enumerations in [check_count.py](check_count.py) agreed on every tuple for all 54 admissible ordered factor pairs across seven parameter sets. These are development checks on [Count.md](Count.md). The general bound, its use in a spectral estimate and independent verification remain separate questions.

Run `bash g41/verify.sh --quick` from the collection root.

The first enumeration scans units, finds each inverse by search and directly tests representatives for every rotation in (1). The second generates signed divisors of allowed first products and applies the offset and product restrictions in (3). It then enumerates possible lifts, discards nonunits, recovers the rotations from each coordinate and requires them to agree. The comparison includes each unit and both rotations for each representative tuple. The two paths share the admissible factor ranges and size cutoffs.

| Products equal to $E$ | Full tuples |
|---|---:|
| Neither | 12,248 |
| First only | 698 |
| Second only | 698 |
| Both | 452 |
| Total | 14,096 |

Of 13,052 combinations of ordered factors and representatives passing (3) and the size and nonzero tests, 8,532 admitted a lift. Totals count combinations separately within each parameter set. The full tuples included 3,536 with equal factors, 2,852 with distinct factors sharing a divisor, 8,528 with a negative product and 928 with negative $E$. Both rotations were zero in 11,104 tuples. Nonzero nonunit rotations occurred 264 times on the first side and 272 on the second. These categories overlap.

Two mutations expose the roles of specific hypotheses.

* In the `split` case, take $(a,a',b,q,q')=(3,5,2,2,1)$, $z=1$, $(r_1,s_1,r_2,s_2)=(-10,1,-8,1)$. Rotations 0 and 1 on the two $r$ coordinates satisfy the separate congruences and both product conditions. Their difference in representatives is 2, which fails divisibility by $qbg=4$. No common rotation works.
* In the `lifts` case, take $a=a'=3$, $q=q'=b=5$, all four representatives 5. There are 12 distinct unit lifts. Omitting $g$ from the stated lift estimate would give 10 and omitting $\gcd(q,b)$ would give 6. This tests the intermediate estimate with its stated constant.
