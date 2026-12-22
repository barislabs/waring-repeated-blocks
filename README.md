# The exact Waring order for repeated digit blocks

**Baris Ari · BarisLabs**  
Independent research in formal mathematics with human-directed AI assistance.

Fix a base $b \ge 2$ and a repetition count $k \ge 2$. Write a positive
integer in base $b$ without leading zeroes, then repeat the block $k$ times.
For example, repeating the binary block `10` three times gives `101010`,
or 42. Equal summands are allowed.

The common divisor is $g = \gcd(k, 1 + b + \cdots + b^{k-1})$. Every sufficiently
large multiple of $g$ is a sum of at most $b^{k-1}+k$ repetitions. Each smaller
bound misses arbitrarily large multiples. This settles the eventual order
for every base and repetition count in this range. For binary cubes the answer
is seven. The theorem gives no last exception.

## What to inspect

[Theorem 1 of the paper](https://github.com/barislabs/math-research/blob/0545356616ba9d342d22ea55d9ad5499a58d7636/waring/waring.pdf)
is the source of the main statement. [Challenge.lean](Challenge.lean) contains
the six definitions and three statements. [Solution.lean](Solution.lean)
gives the complete proof. Both use the namespace `AllBasesWaring`.

| Declaration | Meaning |
| --- | --- |
| `exactOrder` | `IsLeast` gives both sufficiency and optimality. The threshold may depend on the base and the repetition count. |
| `isRepetition_iff_concat` | The block formula equals the value of the concatenated canonical digits. |
| `dvd_every_repetition_iff` | The common divisors are precisely the divisors of $g$. |

Lean numbers the block lengths from zero, so index $m$ describes $m+1$
digits. The threshold quantifier comes before the target. A list of summands
allows repetitions and its length is bounded above, with no exact-length
restriction.

The lower bound counts the possible residues just before a longer block
becomes available. For the upper bound, two long block lengths control errors
when rounding a real solution to an integral one. Two overlapping families
of intervals then cover all sufficiently large targets. In the formal proof,
bounds on minors and Cramer estimates give the lifting results. The last
correction uses a finite set of attainable errors. The formal rounding lemma
needs only natural targets. The paper also treats negative targets and
uses a line in the space of solutions. These differences leave the statement of
Theorem 1 unchanged.

## Reproduce the checks

Use the committed manifest with Lean 4.36.0 and Mathlib
[`fc4f59e5`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From the project root, with Elan and Git available, run the following.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
```

For the standard sandboxed comparison on a Linux system with working
bubblewrap and user namespaces, run `lake comparator`. The checked names and
allowed axioms are in [comparator.json](comparator.json). The three
intentional `sorry` placeholders are confined to the statement file.
All six definitions have bodies on both sides. The Solution uses only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

## Sources, credit and reuse

This is a self-contained port of the
[v1.1.0 development](https://github.com/barislabs/math-research/blob/0545356616ba9d342d22ea55d9ad5499a58d7636/Proofs/ExactOrder.lean).
It updates imports, lemma names and module visibility for Lean 4.36.0.
The original and this port have the same mathematical statements.

Daniel M. Kane, Carlo Sanna and Jeffrey Shallit developed the
[common divisor and Vandermonde approach](https://doi.org/10.1007/s00493-019-3933-3).
P. Madhusudan, Dirk Nowotka, Aayush Rajasekaran and Jeffrey Shallit proved the
[optimal order four for binary squares](https://doi.org/10.4230/LIPIcs.MFCS.2018.18).

Baris Ari directed the investigation through BarisLabs. OpenAI Codex agents
developed the mathematics, drafted the manuscript, wrote and ported the Lean
proof, and performed separate agent reviews. See
[formalization.yaml](formalization.yaml) for the roles and scope.
No claim of human peer review, endorsement or priority is made.

The port retains the [Apache 2.0 licence](LICENSE) of the original Lean
development. The linked paper and dependencies retain their own terms.
