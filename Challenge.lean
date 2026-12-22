module

/-
SPDX-License-Identifier: Apache-2.0

Adapted from Proofs/ExactOrder.lean in Baris Ari · BarisLabs, Math Research v1.1.0.
Release: https://github.com/barislabs/math-research/releases/tag/v1.1.0
Source revision: 0545356616ba9d342d22ea55d9ad5499a58d7636
Baris Ari directed the research. OpenAI Codex agents developed and checked the
original argument and Lean proof. This adaptation uses Lean's module system
and the corresponding Mathlib release for the Palomar project.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Exact Waring order for repeated digit blocks

For a base `b ≥ 2` and repetition count `k ≥ 2`, a repetition has a canonical
base-`b` expansion consisting of `k` copies of one nonempty block.
If the block has length `m + 1` and value `a`, its repetition has value
`a * blockFactor k (b ^ (m + 1))`. For example, repeating the binary block
`10` three times gives `101010`, the number 42.

Every sufficiently large multiple of the gcd of the repetitions is a
sum of at most `b ^ (k - 1) + k` repetitions. The list of summands may
contain equal entries. No smaller bound works for all sufficiently
large multiples. The two accompanying theorems relate the arithmetic
definitions to canonical digit concatenation and the gcd of all repetitions.

The source is BarisLabs' *The exact Waring order for repeated digit blocks*,
Theorem 1, in Math Research v1.1.0. The common divisor and the
Vandermonde approach build on work of Kane, Sanna and Shallit.
-/

open Finset

namespace AllBasesWaring

/-- The multiplier that concatenates `k` copies at block scale `x`. -/
@[expose] public def blockFactor (k x : ℕ) : ℕ := ∑ i ∈ range k, x ^ i

/-- A positive base-`b` block of length `m + 1`. -/
@[expose] public def Block (b m a : ℕ) : Prop := b ^ m ≤ a ∧ a < b ^ (m + 1)

/-- A single base-`b` repeated block, with zero-based block length `m`. -/
@[expose] public def IsRepetition (b k n : ℕ) : Prop :=
  ∃ m a : ℕ, Block b m a ∧ n = a * blockFactor k (b ^ (m + 1))

/-- The common divisor of the repeated blocks. -/
@[expose] public def commonDivisor (b k : ℕ) : ℕ := k.gcd (blockFactor k b)

/-- Every sufficiently large multiple of the common divisor is a sum of at most `w` terms. -/
@[expose] public def IsAsymptoticOrder (b k w : ℕ) : Prop :=
  ∃ threshold : ℕ, ∀ n : ℕ, threshold ≤ n → commonDivisor b k ∣ n →
    ∃ terms : List ℕ, terms.length ≤ w ∧ terms.sum = n ∧
      ∀ a ∈ terms, IsRepetition b k a

/-- The exact Waring-order proposition for every base and repetition count at least two. -/
@[expose] public def ExactOrder : Prop :=
  ∀ b k : ℕ, 2 ≤ b → 2 ≤ k →
    IsLeast {w : ℕ | IsAsymptoticOrder b k w} (b ^ (k - 1) + k)

/-- A repetition is the concatenation of the canonical digits of a positive block.
For `k = 0`, the empty sum and the empty digit list both represent zero. -/
public theorem isRepetition_iff_concat {b k n : ℕ} (hb : 1 < b) :
    IsRepetition b k n ↔ ∃ a : ℕ, 0 < a ∧
      n = Nat.ofDigits b (List.replicate k (b.digits a)).flatten := by
  sorry

/-- The common divisors of all repetitions are exactly the divisors of the stated gcd. -/
public theorem dvd_every_repetition_iff {b k d : ℕ} (hb : 2 ≤ b) (hk : 0 < k) :
    (∀ n : ℕ, IsRepetition b k n → d ∣ n) ↔ d ∣ commonDivisor b k := by
  sorry

/-- The least eventual bound on the number of summands is `b ^ (k - 1) + k`. -/
public theorem exactOrder : ExactOrder := by
  sorry

end AllBasesWaring
