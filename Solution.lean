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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact Waring order for repeated digit blocks

For bases and repetition counts at least two, the least asymptotic order
is `b ^ (k - 1) + k`. The theorem `exactOrder` proves this for sufficiently
large multiples of the common divisor, allowing repeated summands.

The definitions use the block coefficients of Kane, Sanna and Shallit
(arXiv:1801.04483). The proof follows `waring/waring.tex`. The lower bound
counts the residues available just before the next block length. For the
upper bound, the selected block factors have the required gcd. The moment
lifts and adjustment of two long coefficients give uniform rounding, so
the intervals of representable targets cover all sufficiently large values.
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

/-- Split the geometric sum at the first `k` powers. -/
private theorem blockFactor_add (k l x : ℕ) :
    blockFactor (k + l) x = blockFactor k x + x ^ k * blockFactor l x := by
  simp [blockFactor, sum_range_add, pow_add, mul_sum]

/-- Group a geometric sum into `l` groups of `k` terms. -/
private theorem blockFactor_mul (k l x : ℕ) :
    blockFactor (k * l) x = blockFactor k x * blockFactor l (x ^ k) := by
  induction l with
  | zero => simp [blockFactor]
  | succ l ih =>
      rw [Nat.mul_succ, blockFactor_add, ih, pow_mul]
      simp only [blockFactor, geom_sum_succ', mul_add]
      ac_rfl

/-- Reduction modulo `d` commutes with the geometric sum. -/
private theorem cast_blockFactor {d : ℕ} (k x : ℕ) :
    (blockFactor k x : ZMod d) = ∑ i ∈ range k, (x : ZMod d) ^ i := by
  simp [blockFactor]

/-- A zero geometric sum modulo `d` makes the corresponding power one. -/
private theorem pow_eq_one_of_dvd_blockFactor {d k x : ℕ} (h : d ∣ blockFactor k x) :
    (x : ZMod d) ^ k = 1 := by
  apply sub_eq_zero.mp
  rw [← geom_sum_mul, ← cast_blockFactor, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul]

/-- At one, a geometric sum equals the number of terms. -/
private theorem cast_blockFactor_of_cast_eq_one {d k x : ℕ} (hx : (x : ZMod d) = 1) :
    (blockFactor k x : ZMod d) = k := by
  rw [cast_blockFactor, hx, one_geom_sum]

/-- Grouping into powers of `p` supplies one factor of `p` at every step. -/
private theorem pow_dvd_blockFactor_of_eq_one {p x : ℕ} (hx : (x : ZMod p) = 1)
    (e : ℕ) : p ^ e ∣ blockFactor (p ^ e) x := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ, blockFactor_mul]
      apply mul_dvd_mul ih
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [cast_blockFactor_of_cast_eq_one (by simp [hx]), ZMod.natCast_self]

/-- The common divisor of the repetitions divides the block factor at every scale. -/
theorem commonDivisor_dvd_blockFactor {b k : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    commonDivisor b k ∣ blockFactor k (b ^ m) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  let x := b ^ m
  have hx : 1 ≤ x := Nat.one_le_pow m b hb
  have hpk : p ^ e ∣ k := hpe.trans (Nat.gcd_dvd_left _ _)
  have hpb : p ^ e ∣ blockFactor k b := hpe.trans (Nat.gcd_dvd_right _ _)
  by_cases h : p ∣ x - 1
  · have hx' : (x : ZMod p) = 1 := by
      have hx0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rwa [Nat.cast_sub hx, Nat.cast_one, sub_eq_zero] at hx0
    obtain ⟨l, rfl⟩ := hpk
    rw [blockFactor_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_blockFactor_of_eq_one hx' e) _
  · change p ^ e ∣ blockFactor k x
    apply (hp.coprime_pow_of_not_dvd h).symm.dvd_of_dvd_mul_right
    rw [blockFactor, geom_sum_mul_of_one_le hx]
    have hpow : (x : ZMod (p ^ e)) ^ k = 1 := by
      simp only [x, Nat.cast_pow, pow_right_comm _ m k, pow_eq_one_of_dvd_blockFactor hpb,
        one_pow]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow k x hx), Nat.cast_pow, hpow, Nat.cast_one, sub_self]

/-- A number divides every repetition exactly when it divides `gcd(k, P(b))`. -/
public theorem dvd_every_repetition_iff {b k d : ℕ} (hb : 2 ≤ b) (hk : 0 < k) :
    (∀ n : ℕ, IsRepetition b k n → d ∣ n) ↔ d ∣ commonDivisor b k := by
  constructor
  · intro hd
    have hmin (m : ℕ) : d ∣ b ^ m * blockFactor k (b ^ (m + 1)) :=
      hd _ ⟨m, b ^ m, ⟨le_rfl, pow_lt_pow_right₀ (by omega) (by omega)⟩, rfl⟩
    have h₁ : d ∣ blockFactor k b := by simpa using hmin 0
    have hu : ((b ^ k : ℕ) : ZMod d) = 1 := by
      rw [Nat.cast_pow, pow_eq_one_of_dvd_blockFactor h₁]
    -- Multiplying by b makes the coefficient of the length-k block one modulo d.
    have h₂ : d ∣ b ^ k * blockFactor k (b ^ k) := by
      simpa only [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk] using
        dvd_mul_of_dvd_right (hmin (k - 1)) b
    apply Nat.dvd_gcd _ h₁
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h₂
    rwa [Nat.cast_mul, hu, one_mul, cast_blockFactor_of_cast_eq_one hu] at hz
  · rintro hd n ⟨m, a, _, rfl⟩
    exact dvd_mul_of_dvd_right (hd.trans (commonDivisor_dvd_blockFactor (by omega) _)) _

/-- The `k - 1` short exponents and the two long exponents in the rounding argument. -/
def IsRoundingExponent (k n L r m : ℕ) : Prop :=
  (∃ i : ℕ, i < k - 1 ∧ m = n + i) ∨ m = n + L ∨ m = n + L + r

/-- The selected exponents meet every residue class modulo `k`. -/
private theorem roundingExponent_mod {k n L r t : ℕ} (ht : t < k)
    (hL : L % k = k - 1) : ∃ m : ℕ, IsRoundingExponent k n L r m ∧ m % k = t := by
  let i := (t + k - n % k) % k
  have hn := Nat.mod_lt n (by omega : 0 < k)
  have hi : i < k := Nat.mod_lt _ (by omega)
  have hsum : n % k + (t + k - n % k) = t + k := by omega
  have hmod : (n + i) % k = t := by
    calc
      (n + i) % k = (n % k + (t + k - n % k)) % k := by simp [i]
      _ = t := by rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  by_cases h : i < k - 1
  · exact ⟨n + i, Or.inl ⟨i, h, rfl⟩, hmod⟩
  · have heq : i = L % k := by omega
    exact ⟨n + L, Or.inr (Or.inl rfl), by simpa [heq] using hmod⟩

/-- The block factors used for rounding have exactly the required common divisor. -/
theorem dvd_roundingFactors_iff {b k n L r d : ℕ} (hb : 1 ≤ b) (hk : 2 ≤ k)
    (hL : L % k = k - 1) (hcop : L.Coprime r) :
    (∀ m : ℕ, IsRoundingExponent k n L r m → d ∣ blockFactor k (b ^ m)) ↔
      d ∣ commonDivisor b k := by
  constructor
  · intro h
    let v := (b : ZMod d) ^ k
    have hv (m : ℕ) (hm : IsRoundingExponent k n L r m) : v ^ m = 1 := by
      simpa only [v, Nat.cast_pow, ← pow_mul, Nat.mul_comm k m] using
        pow_eq_one_of_dvd_blockFactor (h m hm)
    have hn := hv n (Or.inl ⟨0, by omega, by simp⟩)
    have hnL := hv (n + L) (Or.inr (Or.inl rfl))
    have hnLr := hv (n + L + r) (Or.inr (Or.inr rfl))
    rw [pow_add, hnL, one_mul] at hnLr
    rw [pow_add, hn, one_mul] at hnL
    have ho := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hnL)
      (orderOf_dvd_iff_pow_eq_one.mpr hnLr)
    have hv_one : (b : ZMod d) ^ k = 1 := by
      rw [hcop.gcd_eq_one] at ho
      simpa using orderOf_dvd_iff_pow_eq_one.mp ho
    have hzero (t : ℕ) (ht : t < k) : (blockFactor k (b ^ t) : ZMod d) = 0 := by
      obtain ⟨m, hm, hmod⟩ := roundingExponent_mod (n := n) (r := r) ht hL
      have hd := (ZMod.natCast_eq_zero_iff _ _).mpr (h m hm)
      rwa [cast_blockFactor, Nat.cast_pow, pow_eq_pow_mod m hv_one, hmod, ← Nat.cast_pow,
        ← cast_blockFactor] at hd
    have h₀ : (k : ZMod d) = 0 := by simpa [blockFactor, one_geom_sum] using hzero 0 (by omega)
    have h₁ : (blockFactor k b : ZMod d) = 0 := by simpa using hzero 1 (by omega)
    exact Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp h₀)
      ((ZMod.natCast_eq_zero_iff _ _).mp h₁)
  · intro hd m _
    exact hd.trans (commonDivisor_dvd_blockFactor hb m)

/-- Exponents of the short scales and the two long scales in the paper. -/
def roundingExponents (k n L r : ℕ) : Finset ℕ :=
  insert (n + L) (insert (n + L + r) ((range (k - 1)).image (n + ·)))

/-- The finite set and the predicate select the same exponents. -/
private theorem mem_roundingExponents {k n L r m : ℕ} :
    m ∈ roundingExponents k n L r ↔ IsRoundingExponent k n L r m := by
  simp only [roundingExponents, mem_insert, mem_image, mem_range, IsRoundingExponent]
  simp [eq_comm, or_assoc, or_comm]

/-- The first conclusion of Lemma 2, with equality of the gcd. -/
theorem roundingExponents_gcd {b k n L r : ℕ} (hb : 1 ≤ b) (hk : 2 ≤ k)
    (hL : k * r ∣ L + 1) :
    (roundingExponents k n L r).gcd (fun m ↦ blockFactor k (b ^ m)) = commonDivisor b k := by
  have hdiv_k := (dvd_mul_right k r).trans hL
  have hdiv_r := (dvd_mul_left r k).trans hL
  have hmod : L % k = k - 1 := by
    have hzero : (L % k + 1) % k = 0 := by
      simpa using Nat.mod_eq_zero_of_dvd hdiv_k
    have hlt : L % k < k := Nat.mod_lt _ (by omega)
    by_contra! hne
    rw [Nat.mod_eq_of_lt (by omega : L % k + 1 < k)] at hzero
    omega
  have hcop : L.Coprime r :=
    Nat.Coprime.of_dvd_right hdiv_r (by simp [Nat.coprime_self_add_right])
  apply eq_of_forall_dvd'
  intro d
  rw [Finset.dvd_gcd_iff]
  simpa only [mem_roundingExponents] using
    (dvd_roundingFactors_iff (d := d) hb hk hmod hcop)

/-- The coefficient interval consists of precisely the canonical blocks of the stated length. -/
theorem block_iff_digits_length {b m a : ℕ} (hb : 1 < b) :
    Block b m a ↔ (b.digits a).length = m + 1 := by
  rw [Block, ← Nat.lt_digits_length_iff hb a, ← Nat.digits_length_le_iff hb a]
  omega

/-- Taking the value of the concatenation gives the geometric-sum block factor. -/
theorem ofDigits_replicate (b k : ℕ) (digits : List ℕ) :
    Nat.ofDigits b (List.replicate k digits).flatten =
      Nat.ofDigits b digits * blockFactor k (b ^ digits.length) := by
  induction k with
  | zero => simp [blockFactor]
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, ih]
      simp [blockFactor, geom_sum_succ, Nat.mul_add, Nat.mul_left_comm, Nat.add_comm]

/-- The block formula is equivalent to taking the value of repeated canonical digits.
For `k = 0`, the empty sum and the empty digit list both represent zero. -/
public theorem isRepetition_iff_concat {b k n : ℕ} (hb : 1 < b) :
    IsRepetition b k n ↔ ∃ a : ℕ, 0 < a ∧
      n = Nat.ofDigits b (List.replicate k (b.digits a)).flatten := by
  simp only [ofDigits_replicate, Nat.ofDigits_digits]
  constructor
  · rintro ⟨m, a, ha, rfl⟩
    refine ⟨a, lt_of_lt_of_le (Nat.pow_pos (by omega)) ha.1, ?_⟩
    rw [(block_iff_digits_length hb).mp ha]
  · rintro ⟨a, ha, rfl⟩
    have hlen := Nat.length_digits b a hb ha.ne'
    rw [hlen]
    exact ⟨b.log a, a, (block_iff_digits_length hb).mpr hlen, rfl⟩

/-- The sums of exactly `j` integers from a closed interval fill the scaled interval. -/
theorem interval_sum {A B : ℕ} (hab : A ≤ B) (j a : ℕ)
    (hlo : j * A ≤ a) (hhi : a ≤ j * B) :
    ∃ terms : List ℕ, terms.length = j ∧ terms.sum = a ∧
      ∀ x ∈ terms, A ≤ x ∧ x ≤ B := by
  induction j generalizing a with
  | zero => simp_all
  | succ j ih =>
      rw [Nat.succ_mul] at hlo hhi
      let x := max A (a - j * B)
      have hprod := Nat.mul_le_mul_left j hab
      obtain ⟨terms, hlength, hsum, hterms⟩ := ih (a - x) (by omega) (by omega)
      refine ⟨x :: terms, by simp [hlength], by simp [hsum]; omega, ?_⟩
      exact List.forall_mem_cons.mpr ⟨by omega, hterms⟩

/-- When adjacent scaled intervals meet, at most `h` blocks realise any in-range coefficient. -/
theorem interval_sum_atMost {A B h a : ℕ} (hab : A ≤ B)
    (hgap : 2 * A ≤ B + 1) (hh : 0 < h) (hlo : A ≤ a) (hhi : a ≤ h * B) :
    ∃ terms : List ℕ, terms.length ≤ h ∧ terms.sum = a ∧
      ∀ x ∈ terms, A ≤ x ∧ x ≤ B := by
  induction h with
  | zero => omega
  | succ h ih =>
      by_cases ha : 0 < h ∧ a ≤ h * B
      · obtain ⟨terms, hlength, hsum, hterms⟩ := ih ha.1 ha.2
        exact ⟨terms, hlength.trans (Nat.le_succ h), hsum, hterms⟩
      have hself : (h + 1) * A ≤ a := by
        cases h with
        | zero => simpa
        | succ h =>
            have hm := Nat.mul_le_mul_left h hab
            simp only [Nat.succ_mul] at ha ⊢
            omega
      obtain ⟨terms, hlength, hsum, hterms⟩ := interval_sum hab (h + 1) a hself hhi
      exact ⟨terms, hlength.le, hsum, hterms⟩

/-!
## Finite lower bound

For `T = b^(m+1)`, sums just below `b^(k-1) * T^k` need at least `b^(k-1)`
blocks of length `m+1` and cannot use longer ones. The maximal-length terms
vanish modulo `blockFactor k T`. Padding the shorter blocks gives `k-1` slots
with `T/b` choices per slot. There are more target residues than padded lists.
-/

/-- The leading power is strictly smaller than the block factor. -/
private theorem lower_pow_lt_blockFactor {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    x ^ (k - 1) < blockFactor k x := by
  conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [blockFactor, geom_sum_succ']
  exact Nat.lt_add_of_pos_right (geom_sum_pos (Nat.zero_le x) (by omega))

/-- Even the largest allowed block contributes less than the next power. -/
private theorem lower_block_lt {b k l a : ℕ} (hb : 2 ≤ b) (ha : Block b l a) :
    a * blockFactor k (b ^ (l + 1)) < (b ^ (l + 1)) ^ k := by
  have hx : 1 ≤ b ^ (l + 1) := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (b ^ (l + 1) - 1) * blockFactor k (b ^ (l + 1)) :=
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ha.2)
    _ = (b ^ (l + 1)) ^ k - 1 := by rw [mul_comm, blockFactor, geom_sum_mul_of_one_le hx]
    _ < _ := Nat.sub_lt (Nat.pow_pos hx) Nat.zero_lt_one

/-- A longer block would reach the upper endpoint on its own. -/
private theorem lower_block_ge {b k m l a : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hl : m < l) (ha : Block b l a) :
    b ^ (k - 1) * (b ^ (m + 1)) ^ k ≤ a * blockFactor k (b ^ (l + 1)) := by
  obtain _ | k := k
  · omega
  have hbase : 0 < b := by omega
  have h₁ : b ^ (m + 1) ≤ a := (Nat.pow_le_pow_right hbase hl).trans ha.1
  have h₂ : b * b ^ (m + 1) ≤ b ^ (l + 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hbase (by omega)
  rw [Nat.succ_sub_one, pow_succ (b ^ (m + 1)), ← mul_assoc, ← mul_pow, mul_comm _ (b ^ (m + 1))]
  exact Nat.mul_le_mul h₁ ((Nat.pow_le_pow_left h₂ k).trans (lower_pow_lt_blockFactor hk _).le)

/-- Recover the repetition from a block coefficient, including the zero padding. -/
private def lowerShortValue (b k a : ℕ) : ℕ := a * blockFactor k (b ^ (b.digits a).length)

/-- Sum the repetitions represented by the shorter block coefficients. -/
private def lowerShortSum {q : ℕ} (b k : ℕ) (shorts : List (Fin q)) : ℕ :=
  (shorts.map fun i : Fin q ↦ lowerShortValue b k i).sum

/-- Separate the maximal lengths and record the coefficients of the shorter blocks. -/
private theorem lower_encode_summands {b k m : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (terms : List ℕ) (hterms : ∀ a ∈ terms, IsRepetition b k a)
    (hbelow : terms.sum < b ^ (k - 1) * (b ^ (m + 1)) ^ k) :
    ∃ (j : ℕ) (shorts : List (Fin (b ^ m))), j + shorts.length = terms.length ∧
      terms.sum ≤ j * (b ^ (m + 1)) ^ k + shorts.length * (b ^ m) ^ k ∧
      (lowerShortSum b k shorts : ZMod (blockFactor k (b ^ (m + 1)))) = terms.sum := by
  induction terms with
  | nil => exact ⟨0, [], by simp, by simp, by simp [lowerShortSum]⟩
  | cons n terms ih =>
      rw [List.forall_mem_cons] at hterms
      rw [List.sum_cons] at hbelow
      obtain ⟨j, shorts, hlen, hbound, hres⟩ := ih hterms.2 (by omega)
      obtain ⟨l, a, ha, rfl⟩ := hterms.1
      have hshort := lower_block_lt (k := k) hb ha
      have hnotlong : l ≤ m := by
        by_contra! h
        have hge := lower_block_ge hb hk h ha
        omega
      rcases lt_or_eq_of_le hnotlong with (hlt | rfl)
      · have hbpos : 0 < b := by omega
        have hx : b ^ (l + 1) ≤ b ^ m := Nat.pow_le_pow_right hbpos hlt
        let a' : Fin (b ^ m) := ⟨a, ha.2.trans_le hx⟩
        refine ⟨j, a' :: shorts, by simp; omega, ?_, ?_⟩
        · rw [List.sum_cons, List.length_cons, Nat.succ_mul]
          have hpow := Nat.pow_le_pow_left hx k
          omega
        · rw [List.sum_cons, Nat.cast_add, ← hres]
          simp [lowerShortSum, lowerShortValue, a', (block_iff_digits_length (by omega)).mp ha]
      · refine ⟨j + 1, shorts, by simp; omega, ?_, ?_⟩
        · rw [List.sum_cons, Nat.succ_mul]
          omega
        · rw [hres, List.sum_cons, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
            mul_zero, zero_add]

/-- Pad the shorter blocks with zeros and express them as a fixed-length tuple. -/
private theorem lower_pad {b k m d : ℕ} (hb : 2 ≤ b) (shorts : List (Fin (b ^ m)))
    (hlen : shorts.length ≤ d) : ∃ f : Fin d → Fin (b ^ m),
      lowerShortSum b k (List.ofFn f) = lowerShortSum b k shorts := by
  let zeroSlot : Fin (b ^ m) := ⟨0, Nat.pow_pos (by omega)⟩
  let padded := shorts ++ List.replicate (d - shorts.length) zeroSlot
  have hl : padded.length = d := by
    simp only [padded, List.length_append, List.length_replicate]
    omega
  rw [← hl]
  refine ⟨padded.get, ?_⟩
  rw [List.ofFn_get]
  simp [lowerShortSum, padded, zeroSlot, lowerShortValue]

/-- Each missing maximal-length term can be exchanged against an extra shorter term. -/
private theorem lower_few_maximal {h k A B j s : ℕ} (hk : 0 < k) (hab : A ≤ B) (hj : j < h)
    (hcount : j + s ≤ h + (k - 1)) : j * B + s * A ≤ (h - 1) * B + k * A := by
  let gap := h - 1 - j
  have hgap : h - 1 = j + gap := by omega
  have hs := Nat.mul_le_mul_right A (show s ≤ k + gap by omega)
  have he := Nat.mul_le_mul_left gap hab
  rw [Nat.add_mul] at hs
  rw [hgap, Nat.add_mul]
  omega

/-- Every eventual bound needs at least `b^(k-1) + k` summands. -/
theorem order_lower {b k w : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hw : IsAsymptoticOrder b k w) : b ^ (k - 1) + k ≤ w := by
  classical
  by_contra! hsmall
  obtain ⟨threshold, hthreshold⟩ := hw
  -- This choice gives both `4 < T` and `threshold < T`.
  let m := threshold + 3
  let d := k - 1
  let x := b ^ m
  let T := b ^ (m + 1)
  let h := b ^ d
  let g := commonDivisor b k
  let A := x ^ k
  let B := T ^ k
  let C := x ^ d
  let P := blockFactor k T
  have hbpos : 0 < b := by omega
  have hkpos : 0 < k := by omega
  have hdk : d + 1 = k := Nat.sub_add_cancel hkpos
  have hkh : k ≤ h := by simpa only [hdk] using (show d + 1 ≤ h from Nat.lt_pow_self hb)
  have hgh : g ≤ h := (Nat.gcd_le_left _ hkpos).trans hkh
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hkpos
  have hxT : x ≤ T := Nat.pow_le_pow_right hbpos (Nat.le_succ m)
  have hTx : T = b * x := pow_succ' _ _
  have hT : threshold + 4 < T := Nat.lt_pow_self hb
  have hbT : b ≤ T := Nat.le_self_pow (by omega) _
  have hTd : h ≤ T ^ d := Nat.pow_le_pow_left hbT _
  have hC : h * C = T ^ d := by rw [hTx, mul_pow]
  have hPow : B = T ^ d * T := by dsimp [B]; rw [← pow_succ, hdk]
  have hFour : 4 * T ^ d < B := by
    rw [hPow, Nat.mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
  have hR : 2 * k ≤ b ^ k := calc
    2 * k ≤ b * h := Nat.mul_le_mul hb hkh
    _ = b ^ k := by change b * b ^ d = _; rw [← pow_succ', hdk]
  have hHalf : 2 * (k * A) ≤ B := by
    dsimp only [B]
    rw [hTx, mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hR
  have hhb : (h - 1) * B + B = h * B := by
    rw [← Nat.succ_mul, show (h - 1).succ = h from by omega]
  have hA : A ≤ B := Nat.pow_le_pow_left hxT _
  have hTB : T ≤ B := Nat.le_self_pow hkpos.ne' _
  have hBig : B ≤ (h - 1) * B := Nat.le_mul_of_pos_left B (by omega)
  have hgB : g ∣ B - 1 := by
    rw [show B - 1 = P * (T - 1) from (geom_sum_mul_of_one_le (by omega : 1 ≤ T) k).symm]
    exact dvd_mul_of_dvd_left (commonDivisor_dvd_blockFactor (by omega) (m + 1)) _
  -- The `C+1` targets are multiples of `g` inside the critical interval.
  let target (j : Fin (C + 1)) : ℕ := h * (B - 1) - (j : ℕ) * g
  have hjbound (j : Fin (C + 1)) : (j : ℕ) * g ≤ T ^ d := by
    rw [← hC, Nat.mul_comm h]
    exact Nat.mul_le_mul (Nat.le_of_lt_succ j.isLt) hgh
  have hpred : h * (B - 1) + h = h * B := by
    rw [← Nat.mul_succ, show (B - 1).succ = B from by omega]
  have hTarget (j : Fin (C + 1)) : target j + (j : ℕ) * g = h * (B - 1) := by
    have hj := hjbound j
    exact Nat.sub_add_cancel (by omega)
  have hinterval (j : Fin (C + 1)) :
      (h - 1) * B + k * A < target j ∧ target j < h * B := by
    have heq := hTarget j
    have hj := hjbound j
    omega
  -- The assumed eventual representation gives one padded tuple for each target.
  have hencode (j : Fin (C + 1)) : ∃ f : Fin d → Fin x,
      (lowerShortSum b k (List.ofFn f) : ZMod P) + ↑((j : ℕ) * g) = ↑(h * (B - 1)) := by
    obtain ⟨terms, hlength, hsum, hterms⟩ := hthreshold (target j)
      (by have := (hinterval j).1; omega)
      (Nat.dvd_sub (dvd_mul_of_dvd_right hgB _) (dvd_mul_left _ _))
    obtain ⟨l, shorts, hlen, hbound, hres⟩ := lower_encode_summands (m := m) hb hk
      terms hterms (by rw [hsum]; exact (hinterval j).2)
    have hcount : l + shorts.length ≤ h + d := by change w < h + k at hsmall; omega
    have hlong : h ≤ l := by
      by_contra! hlt
      have hbad := lower_few_maximal hkpos hA hlt hcount
      have ha := (hinterval j).1
      change terms.sum ≤ l * B + shorts.length * A at hbound
      omega
    obtain ⟨f, hf⟩ := lower_pad hb (d := d) shorts (by omega)
    exact ⟨f, by rw [hf, hres, hsum, ← Nat.cast_add, hTarget]⟩
  -- Equal tuples would give equal residues, but the differences are smaller than `P`.
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hencode
  have hinj : Function.Injective f := by
    intro j l heq
    have hj := hf j
    rw [heq] at hj
    have hm := add_left_cancel (hj.trans (hf l).symm)
    have hhj := (hjbound j).trans_lt (lower_pow_lt_blockFactor hk T)
    have hhl := (hjbound l).trans_lt (lower_pow_lt_blockFactor hk T)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hhj, Nat.mod_eq_of_lt hhl] at hm
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hgpos hm)
  have hcard := Fintype.card_le_of_injective f hinj
  simp [C] at hcard

end AllBasesWaring

section

/-!
# Uniform lifts for the repeated-block moment matrix

These are the matrix conclusions of Lemmas 2 and 3 of `waring/waring.tex`.
The Vandermonde representation comes from Kane, Sanna and Shallit
(arXiv:1801.04483). Each gcd of a factor `Q - b^i` from the first minor
and `p * Q - b^j` from the second divides the fixed difference
`p * b^i - b^j`. Multiplying these differences and the common short
determinant gives a fixed integer combination of the two minors.
For the real lift, scaling the `Q` column by `Q⁻ᵈ` bounds its entries
and leaves its new determinant factors at least one half.
-/

open Finset Matrix

namespace AllBasesWaring

/-- The `k-1` short nodes and two long nodes of the moment matrix. -/
def momentNode {k : ℕ} (b p Q : ℕ) (i : Option (Fin k)) : ℕ :=
  match i with
  | none => p * Q
  | some i => if i.val + 1 = k then Q else b ^ i.val

/-- The power moment of a coefficient vector on the selected nodes. -/
def moment {R : Type*} [CommSemiring R] {k : ℕ} (q : Option (Fin k) → ℕ)
    (x : Option (Fin k) → R) (j : Fin k) : R :=
  ∑ i, x i * (q i : R) ^ j.val

private theorem momentNode_castSucc {d : ℕ} (b p Q : ℕ) (i : Fin d) :
    momentNode b p Q (some i.castSucc) = b ^ i.val := by
  simp [momentNode, i.isLt.ne]

private theorem momentNode_last {d : ℕ} (b p Q : ℕ) :
    momentNode b p Q (some (Fin.last d)) = Q := by
  simp [momentNode]

private theorem momentNode_none {d : ℕ} (b p Q : ℕ) :
    momentNode (k := d) b p Q none = p * Q := rfl

/-- Separate the pairs involving the last node from the pairs of short nodes. -/
private theorem prod_lt_last {R : Type*} [CommMonoid R] {d : ℕ}
    (f : Fin (d + 1) → Fin (d + 1) → R) :
    (∏ i, ∏ j ∈ Ioi i, f i j) =
      (∏ i : Fin d, ∏ j ∈ Ioi i, f i.castSucc j.castSucc) *
        ∏ i : Fin d, f i.castSucc (Fin.last d) := by
  classical
  rw [Fin.prod_univ_castSucc]
  have hl : Ioi (Fin.last d) = ∅ := by
    ext j
    simp [not_lt_of_ge j.le_last]
  rw [hl, prod_empty, mul_one, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hs : Ioi i.castSucc = insert (Fin.last d) ((Ioi i).map Fin.castSuccEmb) := by
    rw [Fin.map_castSuccEmb_Ioi, insert_right_Ioo (Fin.castSucc_lt_last i)]
    ext j
    simp only [mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h, j.le_last⟩, And.left⟩
  rw [hs, prod_insert, prod_map, mul_comm]
  · rfl
  · rw [Fin.map_castSuccEmb_Ioi]
    simp

private def shortDet {R : Type*} [CommRing R] (b d : ℕ) : R :=
  ∏ i : Fin d, ∏ j ∈ Ioi i, ((b : R) ^ j.val - (b : R) ^ i.val)

private theorem one_le_shortDet {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (b d : ℕ) (hb : 2 ≤ b) : 1 ≤ (shortDet b d : R) := by
  unfold shortDet
  apply Finset.one_le_prod₀
  intro i _
  apply Finset.one_le_prod₀
  intro j hj
  have hij : i < j := mem_Ioi.mp hj
  have hpow : b ^ i.val < b ^ j.val :=
    pow_lt_pow_right₀ (by omega) hij
  have hcast : ((b ^ i.val + 1 : ℕ) : R) ≤ ((b ^ j.val : ℕ) : R) :=
    Nat.cast_le.mpr (Nat.succ_le_of_lt hpow)
  push_cast at hcast
  exact le_sub_iff_add_le.mpr (by simpa [add_comm] using hcast)

private def shortLongMatrix {R : Type*} [CommRing R] {d : ℕ}
    (b : ℕ) (u : R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  (vandermonde (Fin.lastCases u (fun i : Fin d => (b : R) ^ i.val)))ᵀ

private theorem det_shortLong {R : Type*} [CommRing R] {d : ℕ} (b : ℕ) (u : R) :
    (shortLongMatrix (d := d) b u).det =
      shortDet b d * ∏ i : Fin d, (u - (b : R) ^ i.val) := by
  rw [shortLongMatrix, det_transpose, det_vandermonde, prod_lt_last]
  simp [shortDet]

private theorem gcd_prod_dvd_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (a : ℤ) : gcd (∏ i ∈ s, f i) a ∣ ∏ i ∈ s, gcd (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have h := gcd_mul_dvd_mul_gcd a (f i) (∏ j ∈ s, f j)
    rw [gcd_comm a (f i * _), gcd_comm a (f i), gcd_comm a (∏ j ∈ s, f j)] at h
    exact h.trans (mul_dvd_mul dvd_rfl ih)

/-- The product of the fixed differences is divisible by the gcd of the long factors. -/
private theorem gcd_long_dvd {b p d : ℕ} (hb : 2 ≤ b) (hp : b ^ d ≤ p) :
    ∃ T : ℤ, 0 < T ∧ ∀ Q : ℤ,
      gcd (∏ i : Fin d, (Q - (b : ℤ) ^ i.val))
        (∏ j : Fin d, ((p : ℤ) * Q - (b : ℤ) ^ j.val)) ∣ T := by
  refine ⟨∏ i : Fin d, ∏ j : Fin d, ((p : ℤ) * (b : ℤ) ^ i.val - (b : ℤ) ^ j.val),
    ?_, fun Q => ?_⟩
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    have hij : b ^ j.val < b ^ d := pow_lt_pow_right₀ (by omega) j.isLt
    have hi : 1 ≤ b ^ i.val := one_le_pow₀ (by omega)
    have hpj : b ^ j.val < p * b ^ i.val := calc
      b ^ j.val < p := hij.trans_le hp
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * b ^ i.val := Nat.mul_le_mul_left _ hi
    exact sub_pos.mpr (by exact_mod_cast hpj)
  · refine (gcd_prod_dvd_prod_gcd univ _ _).trans (Finset.prod_dvd_prod_of_dvd _ _ ?_)
    intro i _
    rw [gcd_comm]
    refine (gcd_prod_dvd_prod_gcd univ _ _).trans (Finset.prod_dvd_prod_of_dvd _ _ ?_)
    intro j _
    have h := dvd_sub
      (gcd_dvd_left ((p : ℤ) * Q - (b : ℤ) ^ j.val) (Q - (b : ℤ) ^ i.val))
      (dvd_mul_of_dvd_right
        (gcd_dvd_right ((p : ℤ) * Q - (b : ℤ) ^ j.val) (Q - (b : ℤ) ^ i.val)) (p : ℤ))
    convert h using 1
    ring

/-- Integer Bézout gives a fixed positive combination of the two minors. -/
private theorem integral_minors {b p d : ℕ} (hb : 2 ≤ b) (hp : b ^ d ≤ p) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ Q : ℕ, ∃ a c : ℤ,
      a * (shortLongMatrix (d := d) b (Q : ℤ)).det +
        c * (shortLongMatrix (d := d) b ((p : ℤ) * Q)).det = (Δ : ℤ) := by
  obtain ⟨T, hT, hTd⟩ := gcd_long_dvd hb hp
  have hS : 0 < (shortDet b d : ℤ) := lt_of_lt_of_le zero_lt_one (one_le_shortDet b d hb)
  let Δ : ℤ := shortDet b d * T
  have hΔ : 0 < Δ := mul_pos hS hT
  refine ⟨Δ.toNat, by omega, fun Q => ?_⟩
  let F : ℤ := ∏ i : Fin d, ((Q : ℤ) - (b : ℤ) ^ i.val)
  let G : ℤ := ∏ i : Fin d, ((p : ℤ) * Q - (b : ℤ) ^ i.val)
  obtain ⟨c, hc⟩ : gcd F G ∣ T := hTd Q
  rw [← Int.coe_gcd, Int.gcd_eq_gcd_ab] at hc
  refine ⟨c * F.gcdA G, c * F.gcdB G, ?_⟩
  rw [det_shortLong, det_shortLong, Int.toNat_of_nonneg hΔ.le]
  change c * F.gcdA G * (shortDet b d * F) + c * F.gcdB G * (shortDet b d * G) = Δ
  dsimp [Δ]
  rw [hc]
  ring

private theorem shortLong_cramer {d : ℕ} (b : ℕ) (q : ℤ)
    (z : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    let M := shortLongMatrix b q
    (∑ i : Fin d, ((b : ℤ) ^ i.val) ^ j.val * M.cramer z i.castSucc) +
      q ^ j.val * M.cramer z (Fin.last d) = M.det * z j := by
  simpa only [mulVec, dotProduct, Fin.sum_univ_castSucc, shortLongMatrix, transpose_apply,
    vandermonde_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.smul_apply, smul_eq_mul]
    using congrFun (mulVec_cramer (shortLongMatrix b q) z) j

/-- A fixed positive multiple of every integral moment vector has an integral lift. -/
theorem moment_integral_lift {k b p : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b)
    (hp : b ^ (k - 1) ≤ p) :
    ∃ Δ : ℕ, 0 < Δ ∧ ∀ (Q : ℕ) (z : Fin k → ℤ),
      ∃ x : Option (Fin k) → ℤ, ∀ j,
        moment (momentNode b p Q) x j = (Δ : ℤ) * z j := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  obtain ⟨Δ, hΔ, hΔ'⟩ := integral_minors hb hp
  refine ⟨Δ, hΔ, fun Q z => ?_⟩
  obtain ⟨a, c, hac⟩ := hΔ' Q
  let A := shortLongMatrix (d := d) b (Q : ℤ)
  let C := shortLongMatrix (d := d) b ((p : ℤ) * Q)
  let u := A.cramer z
  let v := C.cramer z
  let x : Option (Fin (d + 1)) → ℤ := fun i =>
    match i with
    | none => c * v (Fin.last d)
    | some i => a * u i + c * Fin.lastCases 0 (fun j => v j.castSucc) i
  refine ⟨x, fun j => ?_⟩
  have hu : (∑ i : Fin d, ((b : ℤ) ^ i.val) ^ j.val * u i.castSucc) +
      (Q : ℤ) ^ j.val * u (Fin.last d) = A.det * z j := shortLong_cramer b Q z j
  have hv : (∑ i : Fin d, ((b : ℤ) ^ i.val) ^ j.val * v i.castSucc) +
      ((p : ℤ) * Q) ^ j.val * v (Fin.last d) = C.det * z j := shortLong_cramer b _ z j
  rw [moment, Fintype.sum_option, Fin.sum_univ_castSucc]
  simp only [x, momentNode_last, momentNode_castSucc, momentNode_none, Fin.lastCases_castSucc,
    Fin.lastCases_last, Nat.cast_mul, Nat.cast_pow, mul_zero, add_zero]
  have hac' : a * A.det + c * C.det = (Δ : ℤ) := hac
  conv_rhs => rw [← hac', add_mul, mul_assoc, mul_assoc, ← hu, ← hv]
  simp only [mul_add, Finset.mul_sum]
  have hs (i : Fin d) :
      (a * u i.castSucc + c * v i.castSucc) * ((b : ℤ) ^ i.val) ^ j.val =
        a * (((b : ℤ) ^ i.val) ^ j.val * u i.castSucc) +
        c * (((b : ℤ) ^ i.val) ^ j.val * v i.castSucc) := by ring
  simp_rw [hs, sum_add_distrib]
  ring

/-- Bound each determinant term by taking its replacement-column entry separately. -/
private theorem abs_cramer_le {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {H B : ℝ} (hH : 0 ≤ H) (hM : ∀ i j, |M i j| ≤ H) (z : Fin (d + 1) → ℝ)
    (hz : ∀ i, |z i| ≤ B) (i : Fin (d + 1)) :
    |M.cramer z i| ≤ ((d + 1).factorial : ℝ) * H ^ d * B := by
  rw [cramer_apply, det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin (d + 1)), H ^ d * B := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_prod]
      have hsign : |(↑↑(Equiv.Perm.sign σ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, ← Finset.prod_erase_mul univ _ (mem_univ i)]
      simp only [updateCol_self]
      apply mul_le_mul _ (hz (σ i)) (abs_nonneg _) (pow_nonneg hH _)
      calc
        _ ≤ ∏ _j ∈ univ.erase i, H := by
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro j hj
          rw [updateCol_apply, ite_eq_right (mem_erase.mp hj).1]
          exact hM (σ j) j
        _ = H ^ d := by simp
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

/-- Every real moment vector has a lift bounded uniformly at all sufficiently large scales. -/
theorem moment_real_lift {k b p : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b)
    (_hp : b ^ (k - 1) ≤ p) :
    ∃ (C : ℝ) (Q₀ : ℕ), 0 < C ∧ ∀ (Q : ℕ), Q₀ ≤ Q →
      ∀ (z : Fin k → ℝ) (B : ℝ), 0 ≤ B → (∀ j, |z j| ≤ B) →
        ∃ x : Option (Fin k) → ℝ,
          (∀ j, moment (momentNode b p Q) x j = z j) ∧ ∀ i, |x i| ≤ C * B := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
  let H : ℝ := ((b : ℝ) ^ d) ^ d
  let C : ℝ := ((d + 1).factorial : ℝ) * H ^ d / (1 / 2 : ℝ) ^ d
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hH : 1 ≤ H := one_le_pow₀ (one_le_pow₀ hb')
  have hhalf : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) _
  have hC : 0 < C := div_pos (mul_pos (by positivity)
    (pow_pos (lt_of_lt_of_le zero_lt_one hH) _)) hhalf
  refine ⟨C, 2 * b ^ d, hC, fun Q hQ z B hB hz => ?_⟩
  have hQ' : (2 : ℝ) * (b : ℝ) ^ d ≤ Q := by exact_mod_cast hQ
  have hQ₁ : (1 : ℝ) ≤ Q := by have := one_le_pow₀ hb' (n := d); linarith
  have hQpos : (0 : ℝ) < Q := zero_lt_one.trans_le hQ₁
  have hinv : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ₁
  let v : Fin (d + 1) → ℝ := Fin.lastCases 1 (fun i => (b : ℝ) ^ i.val)
  let w : Fin (d + 1) → ℝ := Fin.lastCases (Q : ℝ)⁻¹ (fun _ => 1)
  let M := (projVandermonde v w)ᵀ
  have hM : ∀ i j, |M i j| ≤ H := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [M, transpose_apply, projVandermonde_apply, v, w, Fin.lastCases_last,
        one_pow, one_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr hQpos.le)]
      exact (pow_le_one₀ (inv_nonneg.mpr hQpos.le) hinv).trans hH
    · simp only [M, transpose_apply, projVandermonde_apply, v, w, Fin.lastCases_castSucc,
        one_pow, mul_one, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ b by positivity)]
      exact (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ hb' j.isLt.le) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ hb') (by omega))
  have hdet : (1 / 2 : ℝ) ^ d ≤ M.det := by
    change (1 / 2 : ℝ) ^ d ≤ ((projVandermonde v w)ᵀ).det
    rw [det_transpose, det_projVandermonde, prod_lt_last]
    simp only [v, w, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
    change (1 / 2 : ℝ) ^ d ≤
      shortDet b d * ∏ i : Fin d, (1 - (b : ℝ) ^ i.val * (Q : ℝ)⁻¹)
    have hprod : (1 / 2 : ℝ) ^ d ≤
        ∏ i : Fin d, (1 - (b : ℝ) ^ i.val * (Q : ℝ)⁻¹) := by
      calc
        _ = ∏ _i : Fin d, (1 / 2 : ℝ) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod₀ (by intros; norm_num)
          intro i _
          have hi : (b : ℝ) ^ i.val ≤ (b : ℝ) ^ d := pow_le_pow_right₀ hb' i.isLt.le
          have hle : (b : ℝ) ^ i.val / (Q : ℝ) ≤ 1 / 2 :=
            (div_le_iff₀ hQpos).mpr (by linarith)
          rw [div_eq_mul_inv] at hle
          linarith
    exact hprod.trans (le_mul_of_one_le_left (hhalf.le.trans hprod) (one_le_shortDet b d hb))
  have hdetpos : 0 < M.det := hhalf.trans_le hdet
  let y : Fin (d + 1) → ℝ := M.det⁻¹ • M.cramer z
  have hy : M *ᵥ y = z := by
    change M *ᵥ (M.det⁻¹ • M.cramer z) = z
    rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hdetpos.ne', one_smul]
  have hyB (i : Fin (d + 1)) : |y i| ≤ C * B := by
    change |M.det⁻¹ * M.cramer z i| ≤ C * B
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hdetpos.le), ← div_eq_inv_mul]
    refine (div_le_div_of_nonneg_right
      (abs_cramer_le M (zero_le_one.trans hH) hM z hz i) hdetpos.le).trans ?_
    have hNum : 0 ≤ ((d + 1).factorial : ℝ) * H ^ d * B :=
      mul_nonneg (by positivity) hB
    calc
      _ ≤ ((d + 1).factorial : ℝ) * H ^ d * B / (1 / 2 : ℝ) ^ d :=
        div_le_div_of_nonneg_left hNum hhalf hdet
      _ = C * B := by simp only [C, div_eq_mul_inv]; ring
  let x : Option (Fin (d + 1)) → ℝ := fun i =>
    match i with
    | none => 0
    | some i => Fin.lastCases ((Q : ℝ)⁻¹ ^ d * y (Fin.last d)) (fun j => y j.castSucc) i
  refine ⟨x, fun j => ?_, fun i => ?_⟩
  · have hj := congrFun hy j
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, M, transpose_apply,
      projVandermonde_apply, v, w, Fin.lastCases_castSucc, Fin.lastCases_last,
      one_pow, one_mul, mul_one] at hj
    rw [moment, Fintype.sum_option, Fin.sum_univ_castSucc]
    simp only [x, momentNode_last, momentNode_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_last, zero_mul, zero_add, Nat.cast_pow]
    rw [← hj]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    · have h : (Q : ℝ)⁻¹ ^ d * (Q : ℝ) ^ j.val = (Q : ℝ)⁻¹ ^ j.rev.val := by
        rw [congrArg (fun n : ℕ => (Q : ℝ)⁻¹ ^ n) j.rev_add_cast.symm,
          pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hQpos.ne',
          one_pow, mul_one]
      rw [mul_right_comm, h]
  · cases i with
    | none => simpa [x] using mul_nonneg hC.le hB
    | some i =>
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [x, Fin.lastCases_last, abs_mul, abs_pow,
          abs_of_nonneg (inv_nonneg.mpr hQpos.le)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) hinv)).trans
          (hyB _)
      · simpa only [x, Fin.lastCases_castSucc] using hyB i.castSucc

end AllBasesWaring

end

/-!
# Upper bound from rounding

At every large power of the base, rounding gives two intervals of representable
targets. Their union overlaps the corresponding union at the next power.
-/

open Filter Finset
open scoped Topology

namespace AllBasesWaring

noncomputable section

/-- Exponents of the relative nodes, with the largest at `none`. -/
def coverExponent (k r L : ℕ) : Option (Fin k) → ℕ
  | none => r + L
  | some i => if i.val + 1 = k then L else i.val

/-- Relative scales, with the largest at `none`. -/
def coverNode (b k r L : ℕ) : Option (Fin k) → ℕ
  | none => b ^ r * b ^ L
  | some i => if i.val + 1 = k then b ^ L else b ^ i.val

/-- Uniform rounding at the selected scales. -/
def CoverRounding (b k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℕ, k - 1 ≤ r →
    ∀ᶠ L : ℕ in atTop, k * r ∣ L + 1 →
      ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, commonDivisor b k ∣ N →
        ∀ y : Option (Fin k) → ℝ,
          ∑ i, y i * (blockFactor k (b ^ n * coverNode b k r L i) : ℝ) = N →
          ∃ x : Option (Fin k) → ℤ,
            ∑ i, x i * (blockFactor k (b ^ n * coverNode b k r L i) : ℤ) = N ∧
            ∀ i, |(x i : ℝ) - y i| < ε * (b ^ n * coverNode b k r L i : ℕ)

private theorem coverNode_eq_pow (b k r L : ℕ) (i : Option (Fin k)) :
    coverNode b k r L i = b ^ coverExponent k r L i := by
  cases i with
  | none => simp [coverNode, coverExponent, pow_add]
  | some i =>
    by_cases h : i.val + 1 = k <;> simp [coverNode, coverExponent, h]

private theorem cast_blockFactor_real (k x : ℕ) :
    (blockFactor k x : ℝ) = ∑ j ∈ range k, (x : ℝ) ^ j := by
  simp [blockFactor]

private def reflectedGeom (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range k, (x⁻¹) ^ j

/-- The factor times the scale is its leading power times a reflected geometric sum. -/
private theorem scale_mul_blockFactor {k x : ℕ} (hx : x ≠ 0) :
    (x : ℝ) * (blockFactor k x : ℝ) = (x : ℝ) ^ k * reflectedGeom k x := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  rw [cast_blockFactor_real, reflectedGeom, mul_sum, mul_sum,
    ← sum_range_reflect (fun j => (x : ℝ) ^ k * ((x : ℝ)⁻¹) ^ j)]
  apply sum_congr rfl
  intro j hj
  have hj' : j + 1 + (k - 1 - j) = k := by simp at hj; omega
  calc
    (x : ℝ) * (x : ℝ) ^ j = (x : ℝ) ^ (j + 1) := by rw [pow_succ, mul_comm]
    _ = (x : ℝ) ^ k * ((x : ℝ)⁻¹) ^ (k - 1 - j) := by
      have hxk : (x : ℝ) ^ k = (x : ℝ) ^ (j + 1) * (x : ℝ) ^ (k - 1 - j) := by
        rw [← pow_add, hj']
      rw [hxk, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx'), mul_one]

/-- At fixed relative scale, the reflected geometric factor tends to one. -/
private theorem tendsto_reflectedGeom {b k : ℕ} {q : ℝ}
    (hb : 2 ≤ b) (hk : k ≠ 0) (hq : 0 < q) :
    Tendsto (fun n : ℕ => reflectedGeom k ((b : ℝ) ^ n * q)) atTop (𝓝 1) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hinv := tendsto_inv_atTop_zero.comp (hpow.atTop_mul_const hq)
  have hsum : Tendsto (fun n : ℕ => ∑ j ∈ range k, (((b : ℝ) ^ n * q)⁻¹) ^ j)
      atTop (𝓝 (∑ j ∈ range k, (0 : ℝ) ^ j)) := by
    exact tendsto_finsetSum _ (fun j _ => hinv.pow j)
  simpa only [reflectedGeom, zero_geom_sum, ite_eq_right hk] using hsum

/-- The normalised contribution tends to the relative scale raised to the order. -/
private theorem tendsto_normalised_mass {b k q u : ℕ}
    (hb : 2 ≤ b) (hk : k ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) :
    Tendsto (fun n : ℕ => (b ^ n * q : ℕ) * (blockFactor k (b ^ n * q) : ℝ) /
      ((b ^ n * u : ℕ) : ℝ) ^ k) atTop (𝓝 (((q : ℝ) / u) ^ k)) := by
  have hb0 : b ≠ 0 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have h := (tendsto_reflectedGeom hb hk hqR).const_mul (((q : ℝ) / u) ^ k)
  simp only [mul_one] at h
  apply h.congr
  intro n
  have hx : b ^ n * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) hq
  rw [scale_mul_blockFactor hx]
  push_cast
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  have hdiv : ((b : ℝ) ^ n * q) / ((b : ℝ) ^ n * u) = (q : ℝ) / u := by
    field_simp
  rw [← hdiv, div_pow]
  ring

/-- Endpoint after taking the limit in the shared scale. -/
private def limitEnd (b k r L : ℕ) (c : ℝ) : ℝ :=
  c + ∑ i : Fin k, 3 / 4 *
    ((coverNode b k r L (some i) : ℝ) / coverNode b k r L none) ^ k

private def normalisedEnd (b k r L : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  let mass := fun i =>
    (b ^ n * coverNode b k r L i : ℕ) * (blockFactor k (b ^ n * coverNode b k r L i) : ℝ) /
      ((b ^ n * coverNode b k r L none : ℕ) : ℝ) ^ k
  c * mass none + ∑ i : Fin k, 3 / 4 * mass (some i)

/-- The scaled endpoint at a fixed pair of long nodes. -/
private theorem tendsto_normalisedEnd {b k r L : ℕ} (hb : 2 ≤ b) (hk : k ≠ 0) (c : ℝ) :
    Tendsto (normalisedEnd b k r L c) atTop (𝓝 (limitEnd b k r L c)) := by
  have hb₀ : b ≠ 0 := by omega
  have hq (i : Option (Fin k)) : coverNode b k r L i ≠ 0 := by
    rw [coverNode_eq_pow]
    exact pow_ne_zero _ hb₀
  have hmass (i : Option (Fin k)) := tendsto_normalised_mass hb hk (hq i) (hq none)
  have hsum := tendsto_finsetSum (univ : Finset (Fin k))
    (fun i _ => (hmass (some i)).const_mul (3 / 4 : ℝ))
  have h := ((hmass none).const_mul c).add hsum
  unfold normalisedEnd limitEnd
  simpa only [div_self (show (coverNode b k r L none : ℝ) ≠ 0
    by exact_mod_cast hq none), one_pow, mul_one] using h

/-- Contribution of the intermediate long node after normalisation. -/
private def dominantShift (b k r : ℕ) : ℝ := 3 / 4 * (((b : ℝ) ^ r)⁻¹) ^ k

/-- As the intermediate long node grows, only its own contribution survives. -/
private theorem tendsto_limitEnd {b k r : ℕ} (hb : 2 ≤ b) (hk : k ≠ 0) (c : ℝ) :
    Tendsto (fun L => limitEnd b k r L c) atTop (𝓝 (c + dominantShift b k r)) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : (b : ℝ) ≠ 0 := by positivity
  have hp := pow_ne_zero r hb₀
  let last : Fin k := ⟨k - 1, by omega⟩
  have hi (i : Fin k) :
      Tendsto (fun L : ℕ => (coverNode b k r L (some i) : ℝ) / coverNode b k r L none)
        atTop (𝓝 (if i = last then ((b : ℝ) ^ r)⁻¹ else 0)) := by
    by_cases hil : i = last
    · have hieq : i.val + 1 = k := by subst i; change k - 1 + 1 = k; omega
      rw [ite_eq_left hil]
      refine tendsto_const_nhds.congr (fun L => ?_)
      simp only [coverNode, hieq, ite_true, Nat.cast_mul, Nat.cast_pow]
      field_simp
    · have hine : i.val + 1 ≠ k := fun he => hil (Fin.ext (by change i.val = k - 1; omega))
      simp only [hil, ite_false]
      have hpow := tendsto_pow_atTop_atTop_of_one_lt hb'
      have hden := hpow.const_mul_atTop (by positivity : 0 < (b : ℝ) ^ r)
      have hdiv := (tendsto_inv_atTop_zero.comp hden).const_mul ((b : ℝ) ^ i.val)
      simpa [coverNode, hine, div_eq_mul_inv, Function.comp_def] using hdiv
  have hsum := tendsto_finsetSum (univ : Finset (Fin k))
    (fun i _ => ((hi i).pow k).const_mul (3 / 4 : ℝ))
  have hs : (∑ i : Fin k, (3 / 4 : ℝ) * (if i = last then ((b : ℝ) ^ r)⁻¹ else 0) ^ k) =
      dominantShift b k r := by
    simp [apply_ite, hk, dominantShift]
  rw [hs] at hsum
  simpa only [limitEnd] using hsum.const_add c

private def Representable (b k N : ℕ) : Prop :=
  ∃ terms : List ℕ, terms.length ≤ b ^ (k - 1) + k ∧ terms.sum = N ∧
    ∀ a ∈ terms, IsRepetition b k a

/-- Smaller coefficients give one block each, while the largest coefficient can be split. -/
private theorem representable_of_coefficients {b k N : ℕ} (hb : 2 ≤ b)
    (m : Option (Fin k) → ℕ) (x : Option (Fin k) → ℤ)
    (hN : ∑ i, x i * (blockFactor k (b ^ (m i + 1)) : ℤ) = N)
    (hlo : ∀ i, (b ^ m i : ℕ) ≤ x i)
    (hsmall : ∀ i : Fin k, x (some i) < (b ^ (m (some i) + 1) : ℕ))
    (hbig : x none ≤ (b ^ (k - 1) * (b ^ (m none + 1) - 1) : ℕ)) :
    Representable b k N := by
  let vals := fun i => (x i).toNat
  have hvals (i : Option (Fin k)) : (vals i : ℤ) = x i :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (hlo i))
  have hl (i : Option (Fin k)) : b ^ m i ≤ vals i := by
    exact_mod_cast (show (b ^ m i : ℕ) ≤ (vals i : ℤ) by rw [hvals]; exact hlo i)
  have hs (i : Fin k) : Block b (m (some i)) (vals (some i)) := by
    refine ⟨hl _, ?_⟩
    exact_mod_cast (show (vals (some i) : ℤ) < (b ^ (m (some i) + 1) : ℕ) by
      rw [hvals]; exact hsmall i)
  have hbig' : vals none ≤ b ^ (k - 1) * (b ^ (m none + 1) - 1) := by
    exact_mod_cast (show (vals none : ℤ) ≤
      (b ^ (k - 1) * (b ^ (m none + 1) - 1) : ℕ) by rw [hvals]; exact hbig)
  have hpos : 0 < b ^ (m none) := pow_pos (by omega) _
  have hdouble : 2 * b ^ m none ≤ b ^ (m none + 1) := by
    rw [pow_succ, mul_comm 2]
    exact Nat.mul_le_mul_left _ hb
  obtain ⟨v, hlen, hsum, hv⟩ := interval_sum_atMost (by omega : b ^ m none ≤ _)
    (by omega : 2 * b ^ m none ≤ (b ^ (m none + 1) - 1) + 1)
    (pow_pos (by omega) (k - 1)) (hl none) hbig'
  have hN' : ∑ i, vals i * blockFactor k (b ^ (m i + 1)) = N := by
    have h' : (∑ i, (vals i : ℤ) * (blockFactor k (b ^ (m i + 1)) : ℤ)) = N := by
      simp only [hvals, hN]
    exact_mod_cast h'
  let u := fun i : Fin k => vals (some i) * blockFactor k (b ^ (m (some i) + 1))
  refine ⟨(v.map (· * blockFactor k (b ^ (m none + 1)))) ++ List.ofFn u, ?_, ?_, ?_⟩
  · simpa only [List.length_append, List.length_map, List.length_ofFn] using
      Nat.add_le_add_right hlen k
  · rw [List.sum_append, List.sum_map_mul_right]
    change (v.map id).sum * _ + _ = N
    simp only [List.map_id_fun, id_eq, hsum, List.sum_ofFn]
    exact (Fintype.sum_option _).symm.trans hN'
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
      exact ⟨m none, a, ⟨(hv _ ha).1, by have := (hv _ ha).2; omega⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      exact ⟨m (some i), vals (some i), hs i, rfl⟩

private def scaleEnd (b k r L : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  let s := fun i => b ^ n * coverNode b k r L i
  c * (s none : ℝ) * (blockFactor k (s none) : ℝ) +
    ∑ i : Fin k, 3 / 4 * (s (some i) : ℝ) * (blockFactor k (s (some i)) : ℝ)

private theorem normalisedEnd_mul {b k r L n : ℕ} (hb : 2 ≤ b) (c : ℝ) :
    normalisedEnd b k r L c n * ((b ^ n * coverNode b k r L none : ℕ) : ℝ) ^ k =
      scaleEnd b k r L c n := by
  have hpos : (0 : ℝ) < (b ^ n * coverNode b k r L none : ℕ) := by
    rw [coverNode_eq_pow]
    push_cast
    positivity
  simp only [normalisedEnd, scaleEnd, add_mul, sum_mul, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')]

/-- Every eligible integer between the two scale endpoints is representable. -/
private theorem representable_of_endpoints {b k r L n N : ℕ} {ε : ℝ}
    (hb : 2 ≤ b) (hk : k ≠ 0) (hn : 1 ≤ n) (hε : 0 < ε) (hεmax : ε < 1 / 4)
    (ht : (b ^ (k - 1) : ℕ) ≤ ε * (b ^ n * coverNode b k r L none : ℕ))
    (hlo : scaleEnd b k r L (1 / (b : ℝ) + 2 * ε) n ≤ N)
    (hhi : (N : ℝ) ≤ scaleEnd b k r L ((b : ℝ) ^ (k - 1) - 2 * ε) n)
    (hround : ∀ y : Option (Fin k) → ℝ,
      ∑ i, y i * (blockFactor k (b ^ n * coverNode b k r L i) : ℝ) = N →
        ∃ x : Option (Fin k) → ℤ,
          ∑ i, x i * (blockFactor k (b ^ n * coverNode b k r L i) : ℤ) = N ∧
          ∀ i, |(x i : ℝ) - y i| < ε * (b ^ n * coverNode b k r L i : ℕ)) :
    Representable b k N := by
  let s := fun i => b ^ n * coverNode b k r L i
  let m := fun i => n + coverExponent k r L i - 1
  let P := fun i => blockFactor k (s i)
  -- Keep the k smaller coefficients at three quarters of their scales.
  let centre := fun i : Fin k => (3 / 4 : ℝ) * s (some i)
  let B : ℝ := ∑ i, centre i * P (some i)
  let Y : ℝ := ((N : ℝ) - B) / P none
  let y (i : Option (Fin k)) : ℝ := i.elim Y centre
  have hs (i : Option (Fin k)) : s i = b ^ (m i + 1) := by
    have hexp : m i + 1 = n + coverExponent k r L i := by dsimp [m]; omega
    simp [s, hexp, coverNode_eq_pow, pow_add]
  have hsPos (i : Option (Fin k)) : 0 < s i := by rw [hs]; positivity
  have hsPosR (i : Option (Fin k)) : (0 : ℝ) < s i := by exact_mod_cast hsPos i
  have hP : (0 : ℝ) < P none := by
    rw [show (P none : ℝ) = (blockFactor k (s none) : ℝ) from rfl, cast_blockFactor_real]
    exact Finset.sum_pos (fun i _ => pow_pos (hsPosR none) i) (nonempty_range_iff.mpr hk)
  have hsum : ∑ i, y i * (P i : ℝ) = N := by
    rw [Fintype.sum_option]
    change Y * (P none : ℝ) + B = N
    rw [div_mul_cancel₀ _ hP.ne']
    ring
  obtain ⟨x, hx, herr⟩ := hround y hsum
  change ∑ i, x i * (P i : ℤ) = N at hx
  change ∀ i, |(x i : ℝ) - y i| < ε * (s i : ℕ) at herr
  have hyL : (1 / (b : ℝ) + 2 * ε) * s none ≤ Y := by
    apply (le_div_iff₀ hP).2
    simpa [scaleEnd, s, P, centre, B, le_sub_iff_add_le] using hlo
  have hyU : Y ≤ ((b : ℝ) ^ (k - 1) - 2 * ε) * s none := by
    apply (div_le_iff₀ hP).2
    simpa [scaleEnd, s, P, centre, B, sub_le_iff_le_add] using hhi
  have hcoefL (i : Option (Fin k)) : (s i : ℝ) / b ≤ (x i : ℝ) := by
    have herrL := (abs_lt.mp (herr i)).1
    cases i with
    | none =>
      change -(ε * s none) < (x none : ℝ) - Y at herrL
      simp only [div_eq_mul_inv] at hyL ⊢
      nlinarith only [herrL, hyL, mul_nonneg hε.le (hsPosR none).le]
    | some i =>
      change -(ε * s (some i)) < (x (some i) : ℝ) - 3 / 4 * s (some i) at herrL
      have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have h := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by positivity : (0 : ℝ) < b)).2
          (show (1 : ℝ) ≤ (1 / 2) * b by linarith)) (hsPosR (some i)).le
      simp only [div_eq_mul_inv] at h ⊢
      nlinarith only [h, herrL, mul_lt_mul_of_pos_right hεmax (hsPosR (some i))]
  have hcoefU (i : Fin k) : (x (some i) : ℝ) < s (some i) := by
    have h := (abs_lt.mp (herr (some i))).2
    change (x (some i) : ℝ) - 3 / 4 * s (some i) < ε * s (some i) at h
    linarith only [h, mul_lt_mul_of_pos_right hεmax (hsPosR (some i))]
  have hbigU : (x none : ℝ) ≤ (b : ℝ) ^ (k - 1) * ((s none : ℝ) - 1) := by
    have h := (abs_lt.mp (herr none)).2
    change (x none : ℝ) - Y < ε * s none at h
    have ht' : (b : ℝ) ^ (k - 1) ≤ ε * s none := by
      simpa only [s, Nat.cast_pow] using ht
    nlinarith only [h, hyU, ht']
  apply representable_of_coefficients hb m x
  · simpa only [P, hs] using hx
  · intro i
    have hh := hcoefL i
    rw [hs, Nat.cast_pow, pow_succ, mul_div_cancel_right₀ _ (by positivity)] at hh
    exact_mod_cast hh
  · intro i
    exact_mod_cast ((hs (some i)) ▸ hcoefU i)
  · have hh : (x none : ℝ) ≤ (b ^ (k - 1) * (s none - 1) : ℕ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ s none by
        have := hsPos none; omega), Nat.cast_one] using hbigU
    exact_mod_cast ((hs none) ▸ hh)

private def bandLeft (b k r : ℕ) (ε : ℝ) : ℝ :=
  1 / (b : ℝ) + 3 * ε + dominantShift b k r

private def bandRight (b k r : ℕ) (ε : ℝ) : ℝ :=
  (b : ℝ) ^ (k - 1) - 3 * ε + dominantShift b k r

private theorem exists_admissible_large {k r : ℕ} (hkr : 0 < k * r) (A : ℕ) :
    ∃ L, A ≤ L ∧ k * r ∣ L + 1 := by
  let L := k * r * (A + 1) - 1
  have h : 1 * (A + 1) ≤ k * r * (A + 1) := Nat.mul_le_mul_right _ (by omega)
  have heq : L + 1 = k * r * (A + 1) := by dsimp [L]; omega
  exact ⟨L, by omega, ⟨A + 1, heq⟩⟩

/-- At each sufficiently large power, one choice of long scales gives a full closed band. -/
private theorem eventually_representable_band {b k r : ℕ} {ε : ℝ}
    (hb : 2 ≤ b) (hk : 2 ≤ k) (hr : k - 1 ≤ r)
    (hε : 0 < ε) (hεmax : ε < 1 / 4) (hround : CoverRounding b k) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, commonDivisor b k ∣ N →
      bandLeft b k r ε * ((b : ℝ) ^ m) ^ k ≤ N →
      (N : ℝ) ≤ bandRight b k r ε * ((b : ℝ) ^ m) ^ k → Representable b k N := by
  let cL : ℝ := 1 / b + 2 * ε
  let cU : ℝ := (b : ℝ) ^ (k - 1) - 2 * ε
  have hk₀ : k ≠ 0 := by omega
  have htL := (tendsto_limitEnd (k := k) (r := r) hb hk₀ cL).eventually_lt_const
    (show cL + dominantShift b k r < bandLeft b k r ε by unfold bandLeft cL; linarith)
  have htU := (tendsto_limitEnd (k := k) (r := r) hb hk₀ cU).eventually_const_lt
    (show bandRight b k r ε < cU + dominantShift b k r by unfold bandRight cU; linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (htL.and (htU.and (hround ε hε r hr)))
  have hkr : 0 < k * r := Nat.mul_pos (by omega) (by omega)
  obtain ⟨L, hLA, hL⟩ := exists_admissible_large hkr A
  obtain ⟨hl, hu, hroundL⟩ := hA L hLA
  have hnl := (tendsto_normalisedEnd hb hk₀ cL (L := L) (r := r)).eventually_lt_const hl
  have hnu := (tendsto_normalisedEnd hb hk₀ cU (L := L) (r := r)).eventually_const_lt hu
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hq : (0 : ℝ) < coverNode b k r L none := by rw [coverNode_eq_pow]; positivity
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hb').atTop_mul_const hq
  have ht := (hpow.const_mul_atTop hε).eventually_ge_atTop ((b : ℝ) ^ (k - 1))
  have ht' : ∀ᶠ n : ℕ in atTop,
      (b ^ (k - 1) : ℕ) ≤ ε * (b ^ n * coverNode b k r L none : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using ht
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (hnl.and (hnu.and (ht'.and ((eventually_ge_atTop 1).and (hroundL hL)))))
  refine eventually_atTop.mpr ⟨n₀ + r + L, fun m hm N hN hLo hHi => ?_⟩
  let n := m - r - L
  have hn : n₀ ≤ n := by dsimp [n]; omega
  obtain ⟨hnl', hnu', ht₁, hn₁, hroundn⟩ := hn₀ n hn
  have hscale : b ^ n * coverNode b k r L none = b ^ m := by
    rw [coverNode_eq_pow, ← pow_add]
    congr 1
    change n + (r + L) = m
    dsimp [n]
    omega
  have hmpos : (0 : ℝ) ≤ ((b : ℝ) ^ m) ^ k := by positivity
  apply representable_of_endpoints hb hk₀ hn₁ hε hεmax ht₁ _ _ (hroundn N hN)
  · have hh := mul_le_mul_of_nonneg_right hnl'.le hmpos
    rw [← Nat.cast_pow, ← hscale, normalisedEnd_mul hb, hscale, Nat.cast_pow] at hh
    exact hh.trans hLo
  · have hh := mul_le_mul_of_nonneg_right hnu'.le hmpos
    rw [← Nat.cast_pow, ← hscale, normalisedEnd_mul hb, hscale, Nat.cast_pow] at hh
    exact hHi.trans hh

/-- Successive dilates cover a ray when the upper endpoint reaches the next lower one. -/
private theorem geometric_bands_cover {R lo hi N : ℝ} (hR : 1 < R) (hlo : 0 < lo)
    (hgap : R * lo ≤ hi) {m₀ : ℕ} (hN : lo * R ^ m₀ ≤ N) :
    ∃ m : ℕ, m₀ ≤ m ∧ lo * R ^ m ≤ N ∧ N ≤ hi * R ^ m := by
  have hm₀ : R ^ m₀ ≤ N / lo := (le_div_iff₀' hlo).mpr hN
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near ((one_le_pow₀ hR.le).trans hm₀) hR
  have hge : m₀ ≤ m := by
    by_contra! h
    exact (not_lt_of_ge ((pow_le_pow_right₀ hR.le h).trans hm₀)) hm'
  refine ⟨m, hge, (le_div_iff₀' hlo).mp hm, ?_⟩
  calc
    N ≤ lo * R ^ (m + 1) := ((div_lt_iff₀' hlo).mp hm').le
    _ = (R * lo) * R ^ m := by rw [pow_succ]; ring
    _ ≤ hi * R ^ m := mul_le_mul_of_nonneg_right hgap (by positivity)

/-- Rounding at the two long scales implies the sharp asymptotic upper bound. -/
theorem asymptoticOrder_of_coverRounding {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hround : CoverRounding b k) : IsAsymptoticOrder b k (b ^ (k - 1) + k) := by
  let r := k - 1
  let h : ℝ := (b : ℝ) ^ r
  let R : ℝ := (b : ℝ) ^ k
  let s := dominantShift b k r
  let s' := dominantShift b k (r + 2)
  -- Reserve margins for rounding and for the two successive limits.
  let ε := s / (10 * R)
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (1 : ℝ) ≤ b := by linarith
  have hh : 2 ≤ h := hbR.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hb' (show 1 ≤ r by dsimp [r]; omega)))
  have hR : 2 ≤ R := hbR.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hb' (show 1 ≤ k by omega)))
  have hs₀ : 0 < s := by unfold s dominantShift; positivity
  have hs'_₀ : 0 ≤ s' := by unfold s' dominantShift; positivity
  have hsMax : s ≤ 3 / 4 := by
    unfold s dominantShift
    have hu : ((b : ℝ) ^ r)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hb')
    have hup : (((b : ℝ) ^ r)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) hu
    nlinarith
  have hε : 0 < ε := div_pos hs₀ (by positivity)
  have hRε : R * ε = s / 10 := by
    unfold ε
    have hR₀ : R ≠ 0 := by linarith
    field_simp
  have hεsmall : ε ≤ s / 20 := by
    have := mul_le_mul_of_nonneg_right hR hε.le
    linarith
  have hεmax : ε < 1 / 4 := by linarith
  have hs' : s' = s / R ^ 2 := by
    unfold s s' R dominantShift
    have hcomm : ((b : ℝ) ^ 2) ^ k = ((b : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    rw [pow_add, mul_inv, mul_pow, inv_pow ((b : ℝ) ^ 2) k, hcomm]
    ring
  have hRs' : R * s' ≤ s / 2 := by
    have hR₀ : R ≠ 0 := by linarith
    have hEq : R * s' = s / R := by rw [hs']; field_simp
    rw [hEq]
    apply (div_le_iff₀ (show 0 < R by linarith)).2
    nlinarith only [mul_le_mul_of_nonneg_left hR hs₀.le]
  have hRh : R * (1 / (b : ℝ)) = h := by
    have heq : r + 1 = k := by dsimp [r]; omega
    unfold R h
    rw [← heq, pow_succ]
    field_simp
  have hinv : (1 : ℝ) / b ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  -- The two bands overlap at one scale, and their union reaches the next scale.
  have hmeet : bandLeft b k r ε ≤ bandRight b k (r + 2) ε := by
    change 1 / (b : ℝ) + 3 * ε + s ≤ h - 3 * ε + s'
    linarith
  have hnext : R * bandLeft b k (r + 2) ε ≤ bandRight b k r ε := by
    change R * (1 / (b : ℝ) + 3 * ε + s') ≤ h - 3 * ε + s
    rw [mul_add, mul_add, hRh, ← mul_left_comm, hRε]
    linarith
  have hleft : 0 < bandLeft b k (r + 2) ε := by
    unfold bandLeft
    exact add_pos_of_pos_of_nonneg (by positivity) hs'_₀
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    ((eventually_representable_band hb hk (le_refl r) hε hεmax hround).and
      (eventually_representable_band hb hk (show k - 1 ≤ r + 2 by dsimp [r]; omega)
        hε hεmax hround))
  have hpow (m : ℕ) : ((b : ℝ) ^ m) ^ k = R ^ m := by
    simp only [R, ← pow_mul, Nat.mul_comm m k]
  obtain ⟨threshold, hthreshold⟩ := exists_nat_ge (bandLeft b k (r + 2) ε * R ^ m₀)
  refine ⟨threshold, fun N hN hdiv => ?_⟩
  have hN' : (threshold : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m, hm, hlo, hhi⟩ :=
    geometric_bands_cover (show 1 < R by linarith) hleft hnext (hthreshold.trans hN')
  rw [← hpow] at hlo hhi
  obtain ⟨hBig, hSmall⟩ := hm₀ m hm
  by_cases hu : (N : ℝ) ≤ bandRight b k (r + 2) ε * ((b : ℝ) ^ m) ^ k
  · exact hSmall N hdiv hlo hu
  · exact hBig N hdiv
      ((mul_le_mul_of_nonneg_right hmeet (by positivity)).trans (le_of_not_ge hu)) hhi

end

end AllBasesWaring

/-!
## Rounding the coefficients

The moment difference of two coefficient vectors with the same sum is a
chain of real carries. Adjust the two long coefficients to approximate
those carries by integers. A uniform real lift corrects the residual
moments. Rounding then leaves finitely many possible integral errors, so a
fixed bound suffices to correct every attainable error at the chosen nodes.
-/

open Finset Filter
namespace AllBasesWaring

/-- Round one new coordinate at a time. Later movements have smaller scale. -/
private theorem phaseApprox (d : ℕ) {Q A : ℝ} (hQ : 1 ≤ Q) (hA : 1 ≤ A)
    (w t : ℕ → ℝ) (hw : ∀ i < d, Q ^ i ≤ w i ∧ w i ≤ A * Q ^ i) :
    ∃ (u : ℝ) (m : ℕ → ℤ), |u| ≤ d ∧
      ∀ i < d, |t i - m i - u * w i| ≤ d * A / Q := by
  induction d with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨u, m, hu, hm⟩ := ih fun i hi => hw i (by omega)
    have hq : 0 < Q := by linarith
    have hpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
    have hwd := (hw d (by omega)).1
    have hd : 0 < w d := by linarith
    let a := round (t d - u * w d)
    let e := (t d - u * w d - a) / w d
    have he : |e| * w d ≤ 1 := by
      dsimp [e, a]
      rw [abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
      exact (abs_sub_round _).trans (by norm_num)
    have he' : |e| ≤ 1 := by nlinarith [abs_nonneg e]
    refine ⟨u + e, Function.update m d a, ?_, ?_⟩
    · push_cast
      exact (abs_add_le ..).trans (add_le_add hu he')
    intro i hi
    by_cases h : i = d
    · subst i
      rw [Function.update_self, add_mul, show e * w d = t d - u * w d - a from
        div_mul_cancel₀ _ hd.ne']
      rw [show t d - a - (u * w d + (t d - u * w d - a)) = 0 by ring, abs_zero]
      have : 0 < A := by linarith
      positivity
    have hil : i < d := by omega
    obtain ⟨hl, hh⟩ := hw i hi
    have hw' : 0 ≤ w i := le_trans (by positivity) hl
    have hew : |e * w i| ≤ A / Q := by
      rw [abs_mul, abs_of_nonneg hw', le_div_iff₀ hq]
      have ha : 0 ≤ A := by linarith
      have hh' : w i * Q ≤ A * w d := calc
        _ ≤ A * Q ^ i * Q := by gcongr
        _ = A * Q ^ (i + 1) := by ring
        _ ≤ A * w d := mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ hQ hil).trans hwd) ha
      calc
        _ = |e| * (w i * Q) := by ring
        _ ≤ |e| * (A * w d) := by gcongr
        _ = A * (|e| * w d) := by ring
        _ ≤ A := mul_le_of_le_one_right ha he
    rw [Function.update_of_ne h, add_mul, ← sub_sub]
    apply (abs_sub _ _).trans
    push_cast
    exact (add_le_add (hm i hil) hew).trans (le_of_eq (by ring))

/-- The moment difference of equal sums is a chain of real carries. -/
private theorem realCarries (k : ℕ) (D δ : ℝ) (hd : 0 < D) (hδ : 0 < δ)
    (f : ℕ → ℝ) (hz : ∑ j ∈ range k, D ^ j * f j = 0) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t k = 0 ∧ ∀ j, f j = δ * (D * t (j + 1) - t j) := by
  let t : ℕ → ℝ := Nat.rec 0 fun j a => (f j / δ + a) / D
  have ht : ∀ j, f j = δ * (D * t (j + 1) - t j) := by
    intro j
    rw [show t (j + 1) = (f j / δ + t j) / D from rfl, mul_div_cancel₀ _ hd.ne',
      add_sub_cancel_right, mul_div_cancel₀ _ hδ.ne']
  refine ⟨t, rfl, ?_, ht⟩
  have e : ∑ j ∈ range k, D ^ j * f j =
      ∑ j ∈ range k, (δ * D ^ (j + 1) * t (j + 1) - δ * D ^ j * t j) := by
    apply sum_congr rfl
    intro j _
    rw [ht j]
    ring
  rw [e, sum_range_sub (fun j => δ * D ^ j * t j), show t 0 = 0 from rfl,
    mul_zero, sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- The adjustment of two long coordinates has these moments. -/
noncomputable def phaseWeight (p Q : ℝ) (k j : ℕ) :=
  (p ^ (k - 1) - p ^ j) * Q ^ j

/-- Uniformly approximate a zero sum by integral carries and the two long columns. -/
private theorem carryApprox {k : ℕ} (hk : 2 ≤ k) {p Q δ : ℝ} {D : ℕ}
    (hp : 2 ≤ p) (hQ : 1 ≤ Q) (hd : 0 < D) (hδ : 0 < δ)
    (f : ℕ → ℝ) (hf : ∑ j ∈ range k, D ^ j * f j = 0) :
    ∃ (u : ℝ) (z : ℕ → ℤ), |u| ≤ k ∧
      (∑ j ∈ range k, D ^ j * (z j : ℝ)) = 0 ∧
      ∀ j < k, |f j - δ * D * u * phaseWeight p Q k j - δ * (z j : ℝ)| ≤
        δ * (D * ((k : ℝ) * p ^ (k - 1) / Q) +
          (k : ℝ) * p ^ (k - 1) * Q ^ k + (k : ℝ) * p ^ (k - 1)) := by
  obtain ⟨t, h0, ht, he⟩ := realCarries k D δ (by exact_mod_cast hd) hδ f hf
  let w := phaseWeight p Q k
  let A := p ^ (k - 1)
  have hp1 : 1 ≤ p := by linarith
  have ha : 1 ≤ A := one_le_pow₀ hp1
  have hq : 0 < Q := by linarith
  have hw (i : ℕ) (hi : i < k - 1) : Q ^ i ≤ w i ∧ w i ≤ A * Q ^ i := by
    have hm : p ^ i * p ≤ A := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hp1 hi
    have hw1 : 1 ≤ A - p ^ i := by nlinarith [one_le_pow₀ (n := i) hp1]
    change Q ^ i ≤ (A - p ^ i) * Q ^ i ∧ (A - p ^ i) * Q ^ i ≤ A * Q ^ i
    exact ⟨le_mul_of_one_le_left (by positivity) hw1,
      mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)⟩
  obtain ⟨u, m, hu, hm⟩ := phaseApprox (k - 1) hQ ha w (fun j => t (j + 1)) hw
  have hu' : |u| ≤ k := hu.trans (by exact_mod_cast Nat.sub_le k 1)
  let a := fun j : ℕ => if j = 0 ∨ j = k then (0 : ℤ) else m (j - 1)
  have ha0 : a 0 = 0 := by simp [a]
  have hak : a k = 0 := by simp [a]
  have hm' (i : ℕ) (hi : i < k - 1) : a (i + 1) = m i := by
    simp [a, show i + 1 ≠ k by omega]
  have prev (j : ℕ) (hj : j < k) :
      |t j - (a j : ℝ)| ≤ (k : ℝ) * A * Q ^ k + (k : ℝ) * A := by
    cases j with
    | zero =>
      rw [h0, ha0, Int.cast_zero, sub_zero, abs_zero]
      have : 0 < A := by linarith
      positivity
    | succ i =>
      have hi : i < k - 1 := by omega
      rw [hm' i hi]
      have hwi : 0 ≤ w i := le_trans (by positivity) (hw i hi).1
      have ha' : 0 ≤ A := by linarith
      have he' : |t (i + 1) - (m i : ℝ) - u * w i| ≤ (k : ℝ) * A :=
        (hm i hi).trans ((div_le_self (by positivity) hQ).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) ha'))
      calc
        _ ≤ |u * w i| + |t (i + 1) - (m i : ℝ) - u * w i| := by
          simpa using abs_add_le (u * w i) (t (i + 1) - (m i : ℝ) - u * w i)
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hwi, mul_assoc (k : ℝ) A]
          exact add_le_add (mul_le_mul hu' ((hw i hi).2.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by omega)) ha'))
            hwi (by positivity)) he'
  let z := fun j => (D : ℤ) * a (j + 1) - a j
  refine ⟨u, z, hu', ?_, ?_⟩
  · have eq : ∀ j, (D : ℝ) ^ j * (z j : ℝ) =
        (D : ℝ) ^ (j + 1) * a (j + 1) - (D : ℝ) ^ j * a j := by
      intro j
      dsimp [z]
      push_cast
      ring
    simp_rw [eq]
    rw [sum_range_sub (fun j => (D : ℝ) ^ j * a j)]
    simp [ha0, hak]
  intro j hj
  have hn : |t (j + 1) - (a (j + 1) : ℝ) - u * w j| ≤ (k : ℝ) * A / Q := by
    by_cases h : j < k - 1
    · rw [hm' j h]
      have : 0 ≤ A := by linarith
      exact (hm j h).trans (by gcongr; exact Nat.sub_le k 1)
    have h1 : j + 1 = k := by omega
    have hz : w j = 0 := by simp [w, phaseWeight, show k - 1 = j by omega]
    rw [h1, ht, hak, hz, mul_zero, Int.cast_zero, sub_zero, sub_zero, abs_zero]
    have : 0 ≤ A := by linarith
    positivity
  have eq : f j - δ * D * u * w j - δ * (z j : ℝ) =
      δ * (D * (t (j + 1) - (a (j + 1) : ℝ) - u * w j) - (t j - a j)) := by
    rw [he j]
    dsimp [z]
    push_cast
    ring
  change |f j - δ * D * u * w j - δ * (z j : ℝ)| ≤ _
  rw [eq, abs_mul, abs_of_pos hδ, add_assoc]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  apply (abs_sub ..).trans
  rw [abs_mul, Nat.abs_cast]
  exact add_le_add (mul_le_mul_of_nonneg_left hn (by positivity)) (prev j hj)

/-- Exponents for the nodes give the selected factors. -/
private theorem signedStart {b k r L n N : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hL : k * r ∣ L + 1) (hN : commonDivisor b k ∣ N) :
    ∃ x : Option (Fin k) → ℤ,
      ∑ i, x i * (blockFactor k (b ^ n * coverNode b k r L i) : ℤ) = N := by
  let f (i) := blockFactor k (b ^ n * coverNode b k r L i)
  let g := univ.gcd fun i => (f i : ℤ)
  have hg (i) : g.natAbs ∣ f i := by
    have h : g ∣ (f i : ℤ) := gcd_dvd (mem_univ i)
    simpa using Int.natAbs_dvd_natAbs.mpr h
  have hd : g.natAbs ∣ commonDivisor b k := by
    rw [← roundingExponents_gcd (n := n) (by omega : 1 ≤ b) hk hL, Finset.dvd_gcd_iff]
    intro m hm
    rw [mem_roundingExponents] at hm
    rcases hm with ⟨i, hi, rfl⟩ | rfl | rfl
    · simpa [f, coverNode, show i + 1 ≠ k by omega, pow_add] using hg (some ⟨i, by omega⟩)
    · simpa [f, coverNode, show k - 1 + 1 = k by omega, pow_add] using hg (some ⟨k - 1, by omega⟩)
    · simpa [f, coverNode, pow_add, mul_assoc, mul_comm, mul_left_comm] using hg none
  have hn : g ∣ (N : ℤ) :=
    Int.natAbs_dvd_natAbs.mp (by simpa using hd.trans hN)
  obtain ⟨x, hx⟩ := Finset.gcd_eq_sum_mul univ fun i => (f i : ℤ)
  obtain ⟨t, ht⟩ := hn
  refine ⟨fun i => x i * t, ?_⟩
  change ∑ i, x i * t * (f i : ℤ) = (N : ℤ)
  rw [ht, show g = _ from hx, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- Rearrange the two finite sums in the Vandermonde representation. -/
private theorem evalMoment {k : ℕ} (q : Option (Fin k) → ℕ)
    (D : ℕ) (x : Option (Fin k) → ℝ) :
    ∑ j : Fin k, (D : ℝ) ^ j.val * moment q x j =
      ∑ i, x i * (blockFactor k (D * q i) : ℝ) := by
  simp only [moment, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [blockFactor, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, mul_pow, mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun j => x i * ((D : ℝ) ^ j * (q i : ℝ) ^ j)) k]
  exact sum_congr rfl fun j _ => by ring

/-- Perturbing the two long coefficients by c times the cancelling ratio. -/
private theorem longShift {k b p Q : ℕ} (hk : 2 ≤ k) (hp1 : 1 ≤ p) (c : ℝ)
    (y : Option (Fin k) → ℝ) :
    let q := @momentNode k b p Q
    ∃ y' : Option (Fin k) → ℝ,
      (∀ j, moment q y' j = moment q y j - c * phaseWeight p Q k j.val) ∧
      ∀ i, |y' i - y i| * Q ≤ |c| * (p : ℝ) ^ (k - 1) * (q i : ℝ) := by
  intro q
  let l : Fin k := ⟨k - 1, by omega⟩
  let a (i : Option (Fin k)) := if i = some l then c * (p : ℝ) ^ (k - 1) else 0
  let v (i : Option (Fin k)) := if i = none then c else 0
  have hq : q (some l) = Q := by simp [q, momentNode, l, show k - 1 + 1 = k by omega]
  have hq' : q none = p * Q := rfl
  refine ⟨fun i => y i - (a i - v i), ?_, ?_⟩
  · intro j
    simp only [moment, sub_mul, sum_sub_distrib, a, v, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, hq, hq', Nat.cast_mul, mul_pow, phaseWeight]
    ring
  · intro i
    by_cases h : i = some l
    · subst i
      simp only [a, v, ite_true, reduceCtorEq, ite_false, sub_zero, hq]
      simp [abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ (k - 1))]
    by_cases hn : i = none
    · subst i
      simp only [a, v, h, ite_false, ite_true, zero_sub, sub_neg_eq_add, add_sub_cancel_left,
        hq', Nat.cast_mul]
      have hp : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      calc
        _ = |c| * 1 * (Q : ℝ) := by ring
        _ ≤ _ := by gcongr; exact one_le_pow₀ hp; exact le_mul_of_one_le_left (by positivity) hp
    simp only [a, v, h, hn, ite_false, sub_zero, sub_self, abs_zero, zero_mul]
    positivity

/-- Cast a moment of integral coefficients into the reals. -/
private theorem cast_moment {k : ℕ} (q : Option (Fin k) → ℕ)
    (x : Option (Fin k) → ℤ) (j : Fin k) :
    ((moment q x j : ℤ) : ℝ) = moment q (fun i => (x i : ℝ)) j := by
  simp [moment]

/-- Every attainable integral moment in a fixed box has a bounded lift. -/
private theorem smallLift {k : ℕ} (q : Option (Fin k) → ℕ) (B : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Option (Fin k) → ℤ, (∀ j, |moment q x j| ≤ B) →
      ∃ z : Option (Fin k) → ℤ, (∀ j, moment q z j = moment q x j) ∧
        ∀ i, |(z i : ℝ)| ≤ C := by
  classical
  -- Keep only moment vectors that have an integral preimage.
  let S := {s : Fin k → ↥(Finset.Icc (-B) B) //
    ∃ z : Option (Fin k) → ℤ, ∀ j, moment q z j = (s j).val}
  choose z hz using fun s : S => s.property
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × Option (Fin k) => |(z p.1 p.2 : ℝ)|
  refine ⟨max C 0, le_max_right .., fun x hx => ?_⟩
  let s : S := ⟨fun j => ⟨moment q x j, mem_Icc.mpr (abs_le.mp (hx j))⟩, x, fun j => rfl⟩
  exact ⟨z s, hz s, fun i => (hC (s, i)).trans (le_max_left ..)⟩

/-- Rounding entries leaves only finitely many possible integral moment errors. -/
private theorem fibreBound {k : ℕ} (q : Option (Fin k) → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Option (Fin k) → ℤ) (y : Option (Fin k) → ℝ),
      (∀ j, moment q y j = ((moment q x j : ℤ) : ℝ)) →
      ∃ z : Option (Fin k) → ℤ, (∀ j, moment q z j = moment q x j) ∧
        ∀ i, |(z i : ℝ) - y i| ≤ C := by
  classical
  obtain ⟨B, hB⟩ := Finite.exists_le fun j : Fin k =>
    ∑ i, (q i : ℤ) ^ j.val
  obtain ⟨C, hC, h⟩ := smallLift q B
  refine ⟨C + 1, by linarith, fun x y hy => ?_⟩
  let a := fun i => round (y i)
  have ha (i) : |y i - (a i : ℝ)| ≤ 1 := (abs_sub_round _).trans (by norm_num)
  have sub (j) : moment q (x - a) j = moment q x j - moment q a j := by
    simp [moment, sub_mul, sum_sub_distrib]
  have hb (j) : |moment q (x - a) j| ≤ B := by
    apply le_trans _ (hB j)
    rw [sub]
    suffices h' : |((moment q x j : ℤ) : ℝ) - ((moment q a j : ℤ) : ℝ)| ≤
        ∑ i, (q i : ℝ) ^ j.val by exact_mod_cast h'
    rw [← hy, cast_moment, moment, moment, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q i : ℝ) ^ j.val)]
    exact mul_le_of_le_one_left (by positivity) (ha i)
  obtain ⟨z, hz, hz'⟩ := h (x - a) hb
  refine ⟨z + a, fun j => ?_, fun i => ?_⟩
  · have e : moment q (z + a) j = moment q z j + moment q a j := by
      simp [moment, add_mul, sum_add_distrib]
    rw [e, hz, sub, sub_add_cancel]
  · simp only [Pi.add_apply, Int.cast_add, add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add (hz' i) ((abs_sub_comm ..).le.trans (ha i)))

/-- Correct the moments over the reals, then round within their exact fibre. -/
private theorem correction {k : ℕ} (q : Option (Fin k) → ℕ) {C K : ℝ}
    (lift : ∀ (z : Fin k → ℝ) (B : ℝ), 0 ≤ B → (∀ j, |z j| ≤ B) →
      ∃ x : Option (Fin k) → ℝ, (∀ j, moment q x j = z j) ∧ ∀ i, |x i| ≤ C * B)
    (fib : ∀ (x : Option (Fin k) → ℤ) (y : Option (Fin k) → ℝ),
      (∀ j, moment q y j = (moment q x j : ℤ)) →
      ∃ z : Option (Fin k) → ℤ, (∀ j, moment q z j = moment q x j) ∧
        ∀ i, |(z i : ℝ) - y i| ≤ K)
    (x : Option (Fin k) → ℤ) (y : Option (Fin k) → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j, |moment q y j - (moment q x j : ℤ)| ≤ B) :
    ∃ z : Option (Fin k) → ℤ, (∀ j, moment q z j = moment q x j) ∧
      ∀ i, |(z i : ℝ) - y i| ≤ K + C * B := by
  obtain ⟨a, ha, ha'⟩ := lift _ B hB h
  have he (j) : moment q (y - a) j = (moment q x j : ℤ) := by
    have e : moment q (y - a) j = moment q y j - moment q a j := by
      simp only [moment, Pi.sub_apply, sub_mul, sum_sub_distrib]
    rw [e, ha, sub_sub_cancel]
  obtain ⟨z, hz, hz'⟩ := fib x (y - a) he
  refine ⟨z, hz, fun i => ?_⟩
  have h' := hz' i
  rw [Pi.sub_apply, sub_sub_eq_add_sub, add_sub_right_comm] at h'
  exact (show |(z i : ℝ) - y i| ≤ _ by
    simpa using abs_sub ((z i : ℝ) - y i + a i) (a i)).trans (add_le_add h' (ha' i))

/-- The selected integral moment vector still represents the given sum. -/
private theorem integralCorrection {k δ D : ℕ} (q : Option (Fin k) → ℕ)
    (lift : ∀ z : Fin k → ℤ, ∃ x : Option (Fin k) → ℤ, ∀ j,
      moment q x j = (δ : ℤ) * z j)
    (a : Option (Fin k) → ℤ) (z : ℕ → ℤ)
    (hz : ∑ j ∈ range k, (D : ℝ) ^ j * (z j : ℝ) = 0) :
    ∃ x : Option (Fin k) → ℤ,
      (∀ j, moment q x j = moment q a j + (δ : ℤ) * z j.val) ∧
      ∀ t : Option (Fin k) → ℤ, (∀ j, moment q t j = moment q x j) →
        ∑ i, t i * (blockFactor k (D * q i) : ℤ) =
          ∑ i, a i * (blockFactor k (D * q i) : ℤ) := by
  obtain ⟨l, hl⟩ := lift fun j => z j.val
  have hx (j) : moment q (a + l) j = moment q a j + (δ : ℤ) * z j.val := by
    rw [← hl j]
    simp only [moment, Pi.add_apply, add_mul, sum_add_distrib]
  refine ⟨a + l, hx, fun t ht => ?_⟩
  have e : ∑ i, (t i : ℝ) * (blockFactor k (D * q i) : ℝ) =
      ∑ i, (a i : ℝ) * (blockFactor k (D * q i) : ℝ) := by
    rw [← evalMoment, ← evalMoment]
    simp only [← cast_moment, ht, hx, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      mul_add, sum_add_distrib]
    have he : ∑ j : Fin k, (D : ℝ) ^ j.val * (δ * (z j.val : ℝ)) = 0 := by
      simp_rw [mul_left_comm _ (δ : ℝ), ← mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => (D : ℝ) ^ j * (z j : ℝ)), hz, mul_zero]
    rw [he, add_zero]
  exact_mod_cast e

/-- Every chosen node is at least one at a positive scale. -/
private theorem one_le_momentNode {k b p Q : ℕ} (hb : 1 ≤ b) (hp : 1 ≤ p)
    (hQ : 1 ≤ Q) (i : Option (Fin k)) : 1 ≤ momentNode b p Q i := by
  cases i with
  | none => exact Nat.mul_pos hp hQ
  | some i =>
    simp only [momentNode]
    split
    · exact hQ
    · exact one_le_pow₀ hb

/-- Preserve the sum while rounding every coefficient, with error proportional to its scale. -/
private theorem roundAtScale {k b p Q δ : ℕ} {C : ℝ} (hk : 2 ≤ k)
    (hb : 2 ≤ b) (hp : 2 ≤ p) (hQ : 1 ≤ Q) (hδ : 0 < δ) (hC : 0 < C)
    (intLift : ∀ z : Fin k → ℤ, ∃ x : Option (Fin k) → ℤ, ∀ j,
      moment (momentNode b p Q) x j = (δ : ℤ) * z j)
    (realLift : ∀ (z : Fin k → ℝ) (B : ℝ), 0 ≤ B → (∀ j, |z j| ≤ B) →
      ∃ x : Option (Fin k) → ℝ, (∀ j, moment (momentNode b p Q) x j = z j) ∧
        ∀ i, |x i| ≤ C * B) :
    let q := @momentNode k b p Q
    ∃ B : ℝ, ∀ D : ℕ, 0 < D →
      ∀ (a : Option (Fin k) → ℤ) (y : Option (Fin k) → ℝ),
      ∑ i, y i * (blockFactor k (D * q i) : ℝ) =
        ∑ i, (a i : ℝ) * (blockFactor k (D * q i) : ℝ) →
      ∃ t : Option (Fin k) → ℤ,
        (∑ i, t i * (blockFactor k (D * q i) : ℤ) =
          ∑ i, a i * (blockFactor k (D * q i) : ℤ)) ∧
        ∀ i, |(t i : ℝ) - y i| ≤
          ((C + 1) * δ * k * (p : ℝ) ^ (k - 1) / Q) * (D : ℝ) * q i + B := by
  intro q
  obtain ⟨K, hK, hfib⟩ := fibreBound q
  let A := (k : ℝ) * (p : ℝ) ^ (k - 1)
  have hA : 0 ≤ A := by unfold A; positivity
  let fixedError := A * (Q : ℝ) ^ k + A
  refine ⟨K + C * δ * fixedError, fun D hD a y hval => ?_⟩
  let f (j : ℕ) := if hj : j < k then
    moment q y ⟨j, hj⟩ - ((moment q a ⟨j, hj⟩ : ℤ) : ℝ) else 0
  have hf (j : Fin k) : f j.val = moment q y j - ((moment q a j : ℤ) : ℝ) := by
    simp [f, j.isLt]
  have hsum : ∑ j ∈ range k, (D : ℝ) ^ j * f j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (D : ℝ) ^ j * f j)]
    simp only [hf, cast_moment, mul_sub, sum_sub_distrib, evalMoment]
    exact sub_eq_zero.mpr hval
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq_pos : (0 : ℝ) < Q := zero_lt_one.trans_le hq
  obtain ⟨u, z, hu, hz, herr⟩ := carryApprox hk (by exact_mod_cast hp : (2 : ℝ) ≤ p)
    hq hD (by exact_mod_cast hδ : (0 : ℝ) < δ) f hsum
  obtain ⟨x, hx, ht⟩ := integralCorrection q intLift a z hz
  obtain ⟨y', hy', hshift⟩ := longShift (b := b) (Q := Q) hk (by omega : 1 ≤ p)
    ((δ : ℝ) * D * u) y
  let E := (δ : ℝ) * (D * (A / Q) + fixedError)
  have hE (j : Fin k) : |moment q y' j - (moment q x j : ℤ)| ≤ E := by
    have e := herr j.val j.isLt
    rw [hf] at e
    change |moment (momentNode b p Q) y' j - (moment q x j : ℤ)| ≤ _
    rw [hy', hx, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    unfold q at e ⊢
    rw [show ∀ x a b z : ℝ, x - b - (a + z) = x - a - b - z by intros; ring]
    exact e.trans (le_of_eq (by unfold E fixedError A; ring))
  have hE_nonneg : 0 ≤ E := by unfold E fixedError; positivity
  obtain ⟨t, htt, hnear⟩ := correction q realLift hfib x y' E hE_nonneg hE
  refine ⟨t, ht t htt, fun i => ?_⟩
  have hi : (1 : ℝ) ≤ q i := by
    exact_mod_cast one_le_momentNode (by omega : 1 ≤ b) (by omega : 1 ≤ p) hQ i
  have hs : |y' i - y i| ≤ (δ : ℝ) * D * (A / Q) * q i := by
    apply (mul_le_mul_iff_left₀ hq_pos).mp
    calc
      _ ≤ (δ : ℝ) * D * |u| * (p : ℝ) ^ (k - 1) * q i := by
        simpa only [abs_mul, Nat.abs_cast] using hshift i
      _ ≤ (δ : ℝ) * D * k * (p : ℝ) ^ (k - 1) * (q i : ℝ) := by gcongr
      _ = _ := by unfold A; field_simp
  have hcomp : C * δ * D * (A / Q) ≤ C * δ * D * (A / Q) * q i :=
    le_mul_of_one_le_right (by positivity) hi
  calc
    _ ≤ |(t i : ℝ) - y' i| + |y' i - y i| := abs_sub_le ..
    _ ≤ K + C * E + δ * D * (A / Q) * q i := add_le_add (hnear i) hs
    _ = C * δ * D * (A / Q) + (K + C * δ * fixedError + δ * D * (A / Q) * q i) :=
      by unfold E; ring
    _ ≤ C * δ * D * (A / Q) * q i +
        (K + C * δ * fixedError + δ * D * (A / Q) * q i) := add_le_add_left hcomp _
    _ = _ := by unfold A; ring

/-- Choose the long scales first and absorb the fixed rounding error at the final scale. -/
theorem provedRounding {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) : CoverRounding b k := by
  intro ε hε r hr
  let p := b ^ r
  have hp : b ^ (k - 1) ≤ p := Nat.pow_le_pow_right (by omega) hr
  have hp2 : 2 ≤ p := hb.trans ((Nat.le_self_pow (by omega : k - 1 ≠ 0) b).trans hp)
  obtain ⟨δ, hδ, hi⟩ := moment_integral_lift hk hb hp
  obtain ⟨C, Q₀, hC, hR⟩ := moment_real_lift hk hb hp
  let F : ℝ := (C + 1) * δ * k * (p : ℝ) ^ (k - 1)
  have ht : Tendsto (fun n : ℕ => ((b ^ n : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < b by omega))
  have he : 0 < ε / 2 := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop (Q₀ : ℝ)),
    ht.eventually (eventually_gt_atTop (F / (ε / 2)))] with L hL0 hbig hL
  let Q := b ^ L
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hQ0 : Q₀ ≤ Q := by exact_mod_cast hL0
  have hF : F / (Q : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < (Q : ℝ)), mul_comm]
    exact (div_lt_iff₀ he).mp hbig
  obtain ⟨B, hbound⟩ := roundAtScale hk hb hp2 hQ hδ hC (hi Q) (hR Q hQ0)
  have hnodes : @momentNode k b p Q = coverNode b k r L := by
    funext i
    cases i <;> rfl
  rw [hnodes] at hbound
  filter_upwards [ht.eventually (eventually_gt_atTop (B / (ε / 2)))] with n hn N hN y hy
  obtain ⟨a, ha⟩ := signedStart (n := n) hb hk hL hN
  have haR : ∑ i, (a i : ℝ) * (blockFactor k (b ^ n * coverNode b k r L i) : ℝ) =
      (N : ℝ) := by exact_mod_cast ha
  obtain ⟨t, htt, hnear⟩ := hbound (b ^ n) (by positivity) a y (hy.trans haR.symm)
  refine ⟨t, htt.trans ha, fun i => (hnear i).trans_lt ?_⟩
  have hq : (1 : ℝ) ≤ coverNode b k r L i := by
    rw [← hnodes]
    exact_mod_cast one_le_momentNode (by omega : 1 ≤ b) (by omega : 1 ≤ p) hQ i
  have hs : B < (ε / 2) * ((b ^ n : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hn
  rw [Nat.cast_mul]
  calc
    _ < ε / 2 * ((b ^ n : ℕ) : ℝ) * coverNode b k r L i +
        ε / 2 * ((b ^ n : ℕ) : ℝ) * coverNode b k r L i :=
      add_lt_add (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hF (by positivity))
        (by linarith)) (hs.trans_le (le_mul_of_one_le_right (by positivity) hq))
    _ = _ := by ring

/-- The least asymptotic order for repetitions in every base. -/
public theorem exactOrder : ExactOrder := by
  intro b k hb hk
  exact ⟨asymptoticOrder_of_coverRounding hb hk (provedRounding hb hk),
    fun _ hw => order_lower hb hk hw⟩

end AllBasesWaring
