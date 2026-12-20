/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.Polynomial.BalancedDigits
public import ReasLib.MeasureTheory.Integral.PolynomialMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed integer polynomial moments

Shifted weighted sums of integer coefficient rows compute moment numerators.
Balanced digit extraction and integer encoding let a packed quadratic power
verify either the numerator coefficients or their polynomial evaluation.
-/

@[expose] public section

namespace Polynomial.Int

/-- Extracting exactly the outer length of a packed quadratic power recovers its
inner encodings when `τ > 0` and every encoding has absolute value strictly below `τ / 2`. -/
theorem unpack_quadraticPower (g₀ g₁ g₂ : List ℤ) (k : ℕ) (β τ : ℤ) (hτ : 0 < τ)
    (hbound : ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ) :
    unpackBalanced τ (quadraticPower g₀ g₁ g₂ k).length
        ((encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)
      = encodeRow (quadraticPower g₀ g₁ g₂ k) β := by
  rw [← encoded_quadraticPower, ← length_encodeRow (quadraticPower g₀ g₁ g₂ k) β]
  exact unpackBalanced_encoded τ hτ _ hbound

/-- Form `∑ⱼ (L/(i+j+4)) • rⱼ` by integer division and zero-padded addition.
When `L` clears the denominators, this gives the scaled moment numerator. -/
def wsum (L : ℤ) : ℕ → List (List ℤ) → List ℤ
  | _, [] => []
  | i, p :: r => add (scale (L / ((i : ℤ) + 4)) p) (wsum L (i + 1) r)

/-- The integer weighted sum of an empty row is the empty coefficient list. -/
@[simp] lemma wsum_nil (L : ℤ) (i : ℕ) : wsum L i [] = [] := rfl

/-- The integer weighted sum adds the scaled head to the tail sum at offset `i + 1`. -/
@[simp] lemma wsum_cons (L : ℤ) (i : ℕ) (p : List ℤ) (r : List (List ℤ)) :
    wsum L i (p :: r)
      = add (scale (L / ((i : ℤ) + 4)) p) (wsum L (i + 1) r) := rfl

/-- If `L` is divisible by every denominator `i + j + 4` in the row, the integer
weighted numerator evaluates to `L` times the real weighted row. -/
theorem horner_wsum (L : ℤ) : ∀ (r : List (List ℤ)) (i : ℕ) (α : ℝ),
    (∀ j, j < r.length → ((i : ℤ) + j + 4) ∣ L) →
    horner α (wsum L i r) = (L : ℝ) * weightedRow r i α := by
  intro r
  induction r with
  | nil => intro i α _; simp [weightedRow]
  | cons p r ih =>
    intro i α hdvd
    have h0 : ((i : ℤ) + 4) ∣ L := by
      have := hdvd 0 (by simp)
      simpa using this
    obtain ⟨m, hm⟩ := h0
    have hine : ((i : ℤ) + 4) ≠ 0 := by positivity
    have hw : L / ((i : ℤ) + 4) = m := by rw [hm, _root_.Int.mul_ediv_cancel_left _ hine]
    have hcast : ((m : ℤ) : ℝ) * ((i : ℝ) + 4) = (L : ℝ) := by
      rw [hm]; push_cast; ring
    have hi4 : ((i : ℝ) + 4) ≠ 0 := by positivity
    have hrest : ∀ j, j < r.length → (((i + 1 : ℕ) : ℤ) + j + 4) ∣ L := by
      intro j hj
      have := hdvd (j + 1) (by simpa using Nat.succ_lt_succ hj)
      push_cast at this ⊢
      convert this using 2
      ring
    rw [wsum_cons, horner_add, scale, horner_map_mul, hw, ih (i + 1) α hrest]
    simp only [weightedRow]
    field_simp
    linear_combination (horner α p) * hcast

/-- Compute the shifted integer weighted sum directly on the encoded row, with
weight `L / (i + j + 4)` for entry `j`. -/
def encodedWeightedSum (L : ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, a :: s => (L / ((i : ℤ) + 4)) * a + encodedWeightedSum L (i + 1) s

/-- The shifted weighted sum of an empty list of encoded coefficients is zero. -/
@[simp] lemma encodedWeightedSum_nil (L : ℤ) (i : ℕ) : encodedWeightedSum L i [] = 0 := rfl

/-- The shifted weighted sum adds the weighted head to the tail sum at offset `i + 1`. -/
@[simp] lemma encodedWeightedSum_cons (L : ℤ) (i : ℕ) (a : ℤ) (s : List ℤ) :
    encodedWeightedSum L i (a :: s) = (L / ((i : ℤ) + 4)) * a + encodedWeightedSum L (i + 1) s := rfl

/-- Encoding the integer weighted numerator agrees with taking the same shifted
weighted sum of the encoded row entries. -/
lemma encoded_wsum (L : ℤ) : ∀ (r : List (List ℤ)) (i : ℕ) (β : ℤ),
    encoded β (wsum L i r) = encodedWeightedSum L i (encodeRow r β) := by
  intro r
  induction r with
  | nil => intro i β; simp
  | cons p r ih =>
    intro i β
    simp only [wsum_cons, encoded_add, encoded_scale, encodeRow_cons, encodedWeightedSum_cons, ih]

/-- For positive bases and strictly balanced digits, comparing the packed weighted sum
with the encoding of an equal-length candidate verifies its numerator coefficients. -/
theorem wsum_eq_of_packed (g₀ g₁ g₂ : List ℤ) (k : ℕ) (L β τ : ℤ) (Nmom : List ℤ)
    (hβ : 0 < β) (hτ : 0 < τ)
    (hbτ : ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ)
    (hbN : ∀ a ∈ Nmom, 2 * |a| < β)
    (hbW : ∀ a ∈ wsum L 0 (quadraticPower g₀ g₁ g₂ k), 2 * |a| < β)
    (hlen : Nmom.length = (wsum L 0 (quadraticPower g₀ g₁ g₂ k)).length)
    (hcheck : encodedWeightedSum L 0 (unpackBalanced τ (quadraticPower g₀ g₁ g₂ k).length
        ((encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)) = encoded β Nmom) :
    Nmom = wsum L 0 (quadraticPower g₀ g₁ g₂ k) := by
  rw [unpack_quadraticPower g₀ g₁ g₂ k β τ hτ hbτ, ← encoded_wsum] at hcheck
  exact eq_of_encoded_eq_of_balanced β hβ _ _ hbN hbW hlen hcheck.symm

/-- The weighted sum is no longer than the entries it combines. -/
lemma wsum_length_le {m : ℕ} (L : ℤ) : ∀ (r : List (List ℤ)) (i : ℕ),
    (∀ p ∈ r, p.length ≤ m) → (wsum L i r).length ≤ m := by
  intro r
  induction r with
  | nil => intro i _; simp
  | cons p r ih =>
    intro i hr
    have hp := hr p (List.mem_cons_self ..)
    have := ih (i + 1) (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    simp only [wsum_cons, length_add, length_scale]
    omega

/-- The weighted sum's `L¹` norm is at most `L` times the row's. -/
lemma l1_wsum_le (L : ℤ) (hL : 0 ≤ L) : ∀ (r : List (List ℤ)) (i : ℕ),
    l1 (wsum L i r) ≤ L * rowL1 r := by
  intro r
  induction r with
  | nil => intro i; simp
  | cons p r ih =>
    intro i
    have hd : (0 : ℤ) < (i : ℤ) + 4 := by positivity
    have hw0 : 0 ≤ L / ((i : ℤ) + 4) := _root_.Int.ediv_nonneg hL hd.le
    have hw1 : L / ((i : ℤ) + 4) ≤ L := _root_.Int.ediv_le_self _ hL
    have h1 := l1_add_le (scale (L / ((i : ℤ) + 4)) p) (wsum L (i + 1) r)
    rw [l1_scale, abs_of_nonneg hw0] at h1
    have h2 := ih (i + 1)
    have hp := l1_nonneg p
    have hr := rowL1_nonneg r
    simp only [wsum_cons, rowL1_cons]
    nlinarith [h1, h2, hw0, hw1, hp, hr]

/-- For nonnegative `L`, a base strictly greater than twice `L` times the `k`-th power
of the sum of the multiplier norms accommodates every coefficient of the moment numerator. -/
theorem wsum_bound (g₀ g₁ g₂ : List ℤ) (k : ℕ) (L β : ℤ) (hL : 0 ≤ L)
    (hβ : 2 * (L * (l1 g₀ + l1 g₁ + l1 g₂) ^ k) < β) :
    ∀ a ∈ wsum L 0 (quadraticPower g₀ g₁ g₂ k), 2 * |a| < β := by
  intro a ha
  have h1 : |a| ≤ l1 (wsum L 0 (quadraticPower g₀ g₁ g₂ k)) := abs_le_l1 _ a ha
  have h2 := l1_wsum_le L hL (quadraticPower g₀ g₁ g₂ k) 0
  have h3 : L * rowL1 (quadraticPower g₀ g₁ g₂ k) ≤ L * (l1 g₀ + l1 g₁ + l1 g₂) ^ k :=
    mul_le_mul_of_nonneg_left (rowL1_quadraticPower_le g₀ g₁ g₂ k) hL
  omega

/-- For positive bases and strictly balanced digits, the packed weighted-sum comparison
verifies the real evaluation of a candidate numerator when both lists fit within length `m`. -/
theorem pev_wsum_eq_of_packed (g₀ g₁ g₂ : List ℤ) (k m : ℕ) (L β τ : ℤ) (Nmom : List ℤ)
    (hβ : 0 < β) (hτ : 0 < τ)
    (hbτ : ∀ a ∈ encodeRow (quadraticPower g₀ g₁ g₂ k) β, 2 * |a| < τ)
    (hbN : ∀ a ∈ Nmom, 2 * |a| < β)
    (hbW : ∀ a ∈ wsum L 0 (quadraticPower g₀ g₁ g₂ k), 2 * |a| < β)
    (hlenN : Nmom.length ≤ m)
    (hlenW : (wsum L 0 (quadraticPower g₀ g₁ g₂ k)).length ≤ m)
    (hcheck : encodedWeightedSum L 0 (unpackBalanced τ (quadraticPower g₀ g₁ g₂ k).length
        ((encoded β g₀ + encoded β g₁ * τ + encoded β g₂ * τ ^ 2) ^ k)) = encoded β Nmom)
    (α : ℝ) :
    horner α Nmom = horner α (wsum L 0 (quadraticPower g₀ g₁ g₂ k)) := by
  rw [unpack_quadraticPower g₀ g₁ g₂ k β τ hτ hbτ, ← encoded_wsum] at hcheck
  exact horner_eq_of_encoded_eq_of_length_le β hβ m _ _ hlenN hlenW hbN hbW
    hcheck.symm α

end Polynomial.Int
