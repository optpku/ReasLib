/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.IntCoefficients
public import ReasLib.Algebra.Polynomial.OfFn
public import ReasLib.Analysis.Polynomial.BernsteinCertificate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Integer certificates for Bernstein positivity

Integer coefficient lists represent the change from Bernstein to monomial basis.
A scaled coefficient identity with positive Bernstein weights certifies that the
original polynomial is positive on an affine image of the closed unit interval.
Explicit coefficient bounds allow the identity to be checked by comparing integer
encodings in a sufficiently large base, with a homogeneous Horner evaluation
formulation for those comparisons.
-/

@[expose] public section

namespace Polynomial.Int

open scoped BigOperators Polynomial

/-- Tabulate the ascending integer power coefficients of a Bernstein basis polynomial
from signed binomial coefficients, with `k` initial zeros. -/
def basis (n k : ℕ) : List ℤ :=
  List.replicate k 0 ++ List.ofFn (fun j : Fin (n - k + 1) ↦
    (Nat.fast_choose n k : ℤ) * Nat.fast_choose (n - k) j * (-1) ^ (j : ℕ))

/-- Compute the ascending integer power coefficients of a Bernstein expansion weighted by `c`. -/
def expansion (n : ℕ) (c : Fin (n + 1) → ℤ) : List ℤ :=
  sum (List.ofFn (fun k : Fin (n + 1) ↦ scale (c k) (basis n k)))

/-- Tabulate the integer Bernstein basis list using a supplied binomial evaluator,
with `k` initial zeros followed by `n - k + 1` signed entries in ascending degree. -/
def basisWithChoose (choose : ℕ → ℕ → ℕ) (n k : ℕ) : List ℤ :=
  List.replicate k 0 ++ List.ofFn (fun j : Fin (n - k + 1) ↦
    (choose n k : ℤ) * choose (n - k) j * (-1) ^ (j : ℕ))

/-- Compute the integer Bernstein expansion by summing the basis lists from the supplied
binomial evaluator with weights `c`, padding the lists with zeros for addition. -/
def expansionWithChoose (choose : ℕ → ℕ → ℕ) (n : ℕ) (c : Fin (n + 1) → ℤ) : List ℤ :=
  sum (List.ofFn (fun k : Fin (n + 1) ↦ scale (c k) (basisWithChoose choose n k)))

/-- Pointwise agreement with `Nat.fast_choose` gives the standard integer Bernstein expansion
list for every degree `n` and weight function `c`. -/
theorem expansionWithChoose_eq_expansion (choose : ℕ → ℕ → ℕ)
    (h : ∀ n k, choose n k = Nat.fast_choose n k) (n : ℕ) (c : Fin (n + 1) → ℤ) :
    expansionWithChoose choose n c = expansion n c := by
  simp only [expansionWithChoose, expansion, basisWithChoose, basis, h]

/-- Tabulate a Bernstein basis list with supplied binomial and sign functions, placing
`k` zeros before the `n - k + 1` entries in ascending degree. -/
def fastBasis (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ) (n k : ℕ) : List ℤ :=
  List.replicate k 0 ++ List.ofFn (fun j : Fin (n - k + 1) ↦
    (choose n k : ℤ) * choose (n - k) j * sign j)

/-- Form the Bernstein expansion with weights `c` using the supplied binomial and sign
functions, summing the scaled basis lists with zero padding. -/
def fastExpansion (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (n : ℕ) (c : Fin (n + 1) → ℤ) : List ℤ :=
  sum (List.ofFn (fun k : Fin (n + 1) ↦ scale (c k) (fastBasis choose sign n k)))

/-- If the supplied binomial function agrees pointwise with `Nat.fast_choose` and the
sign function gives powers of minus one, the result is the standard integer Bernstein expansion. -/
theorem fastExpansion_sound (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (c : Fin (n + 1) → ℤ) :
    fastExpansion choose sign n c = expansion n c := by
  simp only [fastExpansion, expansion, fastBasis, basis, hchoose, hsign]

/-- Casting the integer Bernstein basis list gives the directly tabulated rational basis list. -/
theorem cast_basis (n k : ℕ) : toRational (basis n k) = Polynomial.Rat.fastBasis n k := by
  simp only [toRational, basis, Polynomial.Rat.fastBasis, List.map_append, List.map_replicate,
    List.map_ofFn, Function.comp_def, _root_.Int.cast_mul, _root_.Int.cast_natCast, _root_.Int.cast_pow, _root_.Int.cast_neg, _root_.Int.cast_one, _root_.Int.cast_zero]

/-- Casting the integer Bernstein expansion gives the rational expansion with the cast weights. -/
theorem cast_expansion (n : ℕ) (c : Fin (n + 1) → ℤ) :
    toRational (expansion n c) = Polynomial.Rat.fastExpansion n (fun k ↦ (c k : ℚ)) := by
  simp only [expansion, cast_sum, List.map_ofFn, Function.comp_def,
    cast_scale, cast_basis, Polynomial.Rat.fastExpansion]

/-- For positive `S` and `E`, positive integer Bernstein weights and a checked integer
coefficient identity certify strict positivity at `A / S + (B / S) * t` throughout the closed unit
interval, with no rational reduction inside the integer identity. -/
theorem positive_affine (n : ℕ) (p c : Fin (n + 1) → ℤ) (A B S E : ℤ)
    (hS : 0 < S) (hE : 0 < E) (hc : ∀ k, 0 < c k)
    (heq : scale E (affine n p A B S) = scale (S ^ n) (expansion n c))
    (t : unitInterval) :
    0 < Polynomial.Rat.evaluate (List.ofFn (fun k ↦ (p k : ℚ)))
      (((A : ℚ) / S : ℚ) + ((B : ℚ) / S : ℚ) * (t : ℝ)) := by
  have hs : (1 : ℝ) ≤ Polynomial.Rat.evaluate (Polynomial.Rat.fastExpansion n (fun k ↦ (c k : ℚ))) t := by
    rw [Polynomial.Rat.evaluate_fastExpansion]
    calc
      (1 : ℝ) = ∑ k : Fin (n + 1), (1 : ℝ) * bernstein n k t := by
        simp only [one_mul, bernstein.probability]
      _ ≤ ∑ k : Fin (n + 1), ((c k : ℚ) : ℝ) * bernstein n k t := by
        apply Finset.sum_le_sum
        intro k _
        have hk : (1 : ℤ) ≤ c k := hc k
        have hk' : (1 : ℝ) ≤ ((c k : ℚ) : ℝ) := by exact_mod_cast hk
        exact mul_le_mul_of_nonneg_right hk' bernstein_nonneg
  have h := congrArg (fun q ↦ Polynomial.Rat.evaluate (toRational q) (t : ℝ)) heq
  rw [cast_scale, cast_affine n p A B S (ne_of_gt hS), Polynomial.Rat.evaluate_scale,
    Polynomial.Rat.evaluate_scale, Polynomial.Rat.evaluate_affineCoefficients, cast_scale, cast_expansion,
    Polynomial.Rat.evaluate_scale] at h
  have hSp : (0 : ℝ) < ((S : ℚ) : ℝ) ^ n := by
    apply pow_pos
    exact_mod_cast hS
  have hEp : (0 : ℝ) < ((E : ℚ) : ℝ) := by exact_mod_cast hE
  have hright : 0 < (((S ^ n : ℤ) : ℚ) : ℝ) *
      Polynomial.Rat.evaluate (Polynomial.Rat.fastExpansion n (fun k ↦ (c k : ℚ))) t := by
    push_cast
    exact mul_pos hSp (lt_of_lt_of_le zero_lt_one hs)
  rw [← h] at hright
  simp only [_root_.Rat.cast_pow] at hright
  exact (mul_pos_iff_of_pos_left hSp).1 ((mul_pos_iff_of_pos_left hEp).1 hright)

/-- Power coefficients of a Bernstein expansion, computed directly without
materializing and adding `n+1` shifted coefficient lists, using supplied binomial
and sign evaluators. -/
def directCoefficient (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (n : ℕ) (c : Fin (n + 1) → ℤ) (j : ℕ) : ℤ :=
  ∑ k : Fin (n + 1), if (k : ℕ) ≤ j then
    c k * (choose n k : ℤ) * choose (n - k) (j - k) * sign (j - k)
    else 0

/-- Tabulate the directly computed power coefficients in ascending order at degrees
zero through `n`, using the supplied binomial and sign evaluators. -/
def directExpansion (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (n : ℕ) (c : Fin (n + 1) → ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (n + 1) ↦ directCoefficient choose sign n c j)

open scoped Classical in
/-- If the supplied binomial and sign functions compute `Nat.fast_choose` and powers
of minus one, the real polynomial reconstructed from the direct coefficients is the
Bernstein expansion with the given weights. -/
theorem directExpansion_polynomial_identity (choose : ℕ → ℕ → ℕ)
    (sign : ℕ → ℤ) (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (c : Fin (n + 1) → ℤ) :
    Polynomial.ofFn (n + 1) (fun j ↦ (directCoefficient choose sign n c j : ℝ)) =
      Polynomial.bernsteinExpansion n (fun k ↦ (c k : ℝ)) := by
  ext j
  rw [coeff_ofFn, bernsteinExpansion, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_bernsteinPolynomial]
  by_cases hj : j < n + 1
  · rw [dite_eq_left hj]
    simp only [directCoefficient, _root_.Int.cast_sum, apply_ite, _root_.Int.cast_mul,
      _root_.Int.cast_natCast, _root_.Int.cast_pow, _root_.Int.cast_neg, _root_.Int.cast_one, _root_.Int.cast_zero,
      hchoose, hsign, ← Nat.choose_eq_fast_choose]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp_all [mul_assoc]
  · rw [dite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hk := k.isLt
    have hkj : (k : ℕ) ≤ j := by omega
    have hlt : n - (k : ℕ) < j - (k : ℕ) := by omega
    simp [hkj, Nat.choose_eq_zero_of_lt hlt]

/-- With correct binomial and sign evaluators, the rational cast of the direct
integer list evaluates on the closed unit interval to the weighted Bernstein sum. -/
theorem evaluate_directExpansion (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (c : Fin (n + 1) → ℤ)
    (t : unitInterval) :
    Polynomial.Rat.evaluate (toRational (directExpansion choose sign n c)) t =
      ∑ k : Fin (n + 1), (c k : ℝ) * bernstein n k t := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval (t : ℝ))
    (directExpansion_polynomial_identity choose sign hchoose hsign n c)
  rw [Polynomial.eval_bernsteinExpansion, Polynomial.ofFn_eq_sum_monomial] at h
  simp only [eval_finsetSum, eval_monomial] at h
  simp only [toRational, directExpansion, List.map_ofFn, Function.comp_def]
  rw [Polynomial.Rat.evaluate_ofFn]
  simpa only [_root_.Rat.cast_intCast] using h

/-- With correct binomial and sign evaluators, the rational cast of the direct Bernstein
coefficient list evaluates to the weighted Bernstein sum at every real argument,
including arguments outside `[0, 1]`. -/
theorem evaluate_directExpansion_unrestricted (choose : ℕ → ℕ → ℕ)
    (sign : ℕ → ℤ) (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (c : Fin (n + 1) → ℤ) (x : ℝ) :
    Polynomial.Rat.evaluate (toRational (directExpansion choose sign n c)) x =
      ∑ k : Fin (n + 1), (c k : ℝ) * (choose n k : ℝ) *
        x ^ (k : ℕ) * (1 - x) ^ (n - k) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval x)
    (directExpansion_polynomial_identity choose sign hchoose hsign n c)
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.bernsteinExpansion] at h
  simp only [eval_finsetSum, eval_monomial, eval_mul, eval_C, eval_pow, eval_X,
    bernsteinPolynomial, eval_natCast, eval_sub, eval_one] at h
  simp only [toRational, directExpansion, List.map_ofFn, Function.comp_def]
  rw [Polynomial.Rat.evaluate_ofFn]
  simpa only [_root_.Rat.cast_intCast, hchoose, ← Nat.choose_eq_fast_choose, mul_assoc] using h

/-- Evaluating the direct Bernstein coefficient list at an integer base is
the corresponding homogeneous sum, with no frequency or interval condition. -/
theorem encoded_directExpansion (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (b : ℤ) (n : ℕ)
    (c : Fin (n + 1) → ℤ) :
    encoded b (directExpansion choose sign n c) =
      ∑ k : Fin (n + 1), (c k * (choose n k : ℤ)) * b ^ (k : ℕ) *
        (1 - b) ^ (n - k) := by
  have h := evaluate_directExpansion_unrestricted choose sign hchoose hsign n c (b : ℝ)
  rw [evaluate_toRational, ← cast_encoded] at h
  exact_mod_cast h

/-- With correct binomial and sign evaluators, the Bernstein encoding at any integer
base `b` is computed by a linear homogeneous Horner fold at `(b, 1 - b)`. -/
theorem encoded_directExpansion_homogeneous (choose : ℕ → ℕ → ℕ)
    (sign : ℕ → ℤ) (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (b : ℤ) (n : ℕ)
    (c : Fin (n + 1) → ℤ) :
    encoded b (directExpansion choose sign n c) =
      Polynomial.homogeneousHorner b (1 - b)
        (List.ofFn (fun k : Fin (n + 1) ↦ c k * (choose n k : ℤ))) := by
  rw [encoded_directExpansion choose sign hchoose hsign, Polynomial.homogeneousHorner_ofFn_degree]

/-- Positive integer Bernstein weights and an identity between the scaled affine list
and the directly tabulated Bernstein list certify strict positivity at
`A / S + (B / S) * t` for `t ∈ [0,1]`. The scales `S` and `E` must be positive,
and the supplied binomial and sign evaluators must compute their stated values. -/
theorem positive_affine_direct (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ)
    (p c : Fin (n + 1) → ℤ) (A B S E : ℤ)
    (hS : 0 < S) (hE : 0 < E) (hc : ∀ k, 0 < c k)
    (heq : scale E (affine n p A B S) =
      scale (S ^ n) (directExpansion choose sign n c)) (t : unitInterval) :
    0 < Polynomial.Rat.evaluate (List.ofFn (fun k ↦ (p k : ℚ)))
      (((A : ℚ) / S : ℚ) + ((B : ℚ) / S : ℚ) * (t : ℝ)) := by
  have hs : (1 : ℝ) ≤ Polynomial.Rat.evaluate (toRational (directExpansion choose sign n c)) t := by
    rw [evaluate_directExpansion choose sign hchoose hsign]
    calc
      (1 : ℝ) = ∑ k : Fin (n + 1), (1 : ℝ) * bernstein n k t := by
        simp only [one_mul, bernstein.probability]
      _ ≤ ∑ k : Fin (n + 1), (c k : ℝ) * bernstein n k t := by
        apply Finset.sum_le_sum
        intro k _
        have hk : (1 : ℤ) ≤ c k := hc k
        have hk' : (1 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast hk
        exact mul_le_mul_of_nonneg_right hk' bernstein_nonneg
  have h := congrArg (fun q ↦ Polynomial.Rat.evaluate (toRational q) (t : ℝ)) heq
  rw [cast_scale, cast_affine n p A B S (ne_of_gt hS), Polynomial.Rat.evaluate_scale,
    Polynomial.Rat.evaluate_scale, Polynomial.Rat.evaluate_affineCoefficients, cast_scale, Polynomial.Rat.evaluate_scale] at h
  have hSp : (0 : ℝ) < ((S : ℚ) : ℝ) ^ n := by
    apply pow_pos
    exact_mod_cast hS
  have hEp : (0 : ℝ) < ((E : ℚ) : ℝ) := by exact_mod_cast hE
  have hright : 0 < (((S ^ n : ℤ) : ℚ) : ℝ) *
      Polynomial.Rat.evaluate (toRational (directExpansion choose sign n c)) t := by
    push_cast
    exact mul_pos hSp (lt_of_lt_of_le zero_lt_one hs)
  rw [← h] at hright
  simp only [_root_.Rat.cast_pow] at hright
  exact (mul_pos_iff_of_pos_left hSp).1 ((mul_pos_iff_of_pos_left hEp).1 hright)

/-- Pointwise agreement of the scaled affine and direct Bernstein coefficients implies
equality of the scaled lists when the supplied binomial and power evaluators are correct. -/
theorem identity_of_direct_coefficients
    (choose : ℕ → ℕ → ℕ) (sign pa pb ps : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (A B S E : ℤ) (hpa : ∀ m, pa m = A ^ m) (hpb : ∀ m, pb m = B ^ m)
    (hps : ∀ m, ps m = S ^ m) (n : ℕ) (p c : Fin (n + 1) → ℤ)
    (h : ∀ j : Fin (n + 1),
      E * affineCoefficient choose pa pb ps n p j =
        S ^ n * directCoefficient choose sign n c j) :
    scale E (affine n p A B S) = scale (S ^ n) (directExpansion choose sign n c) := by
  rw [← fastAffine_sound choose pa pb ps A B S hchoose hpa hpb hps]
  simp only [scale, fastAffine, directExpansion, List.map_ofFn, Function.comp_def]
  congr 1
  funext j
  exact h j

/-- The uniform absolute bound for integer Bernstein-to-power coefficients of degree
parameter `n`, with Bernstein weight bound `C`. -/
def bernsteinBound (n : ℕ) (C : ℤ) : ℤ :=
  ((n + 1 : ℕ) : ℤ) * C * 4 ^ n

/-- The Bernstein coefficient bound is nonnegative for a nonnegative weight bound `C`. -/
theorem bernsteinBound_nonneg (n : ℕ) {C : ℤ} (hC : 0 ≤ C) :
    0 ≤ bernsteinBound n C := by
  unfold bernsteinBound
  positivity

/-- The weight bound `C` gives a coarse uniform absolute bound on every Bernstein-to-power
coefficient computed by correct binomial and sign evaluators, including indices outside the degree range. -/
theorem abs_directCoefficient_le (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (c : Fin (n + 1) → ℤ)
    {C : ℤ} (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C) (j : ℕ) :
    |directCoefficient choose sign n c j| ≤ bernsteinBound n C := by
  let f : Fin (n + 1) → ℤ := fun k ↦ if (k : ℕ) ≤ j then
    c k * (choose n k : ℤ) * choose (n - k) (j - k) * sign (j - k) else 0
  have hterm (k : Fin (n + 1)) : |f k| ≤ C * 4 ^ n := by
    by_cases hk : (k : ℕ) ≤ j
    · have hcn := abs_choose_le_two_pow choose hchoose n k n le_rfl
      have hck := abs_choose_le_two_pow choose hchoose (n - k) (j - k) n
        (Nat.sub_le _ _)
      have hs : |sign (j - k)| = 1 := by simp [hsign, abs_pow]
      have hfirst : |c k| * |(choose n k : ℤ)| ≤ C * 2 ^ n :=
        mul_le_mul (hc k) hcn (abs_nonneg _) hC
      calc
        |f k| = |c k| * |(choose n k : ℤ)| *
            |(choose (n - k) (j - k) : ℤ)| := by
          simp only [f, ite_eq_left hk, abs_mul, hs, mul_one]
        _ ≤ C * 2 ^ n * 2 ^ n :=
          mul_le_mul hfirst hck (abs_nonneg _) (by positivity)
        _ = C * 4 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
    · simp only [f, ite_eq_right hk, abs_zero]
      positivity
  calc
    _ = |∑ k, f k| := rfl
    _ ≤ ∑ k, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (n + 1), C * 4 ^ n :=
      Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = bernsteinBound n C := by simp [bernsteinBound, mul_assoc]

/-- The direct Bernstein-to-power list satisfies the uniform absolute bound when its
weights are bounded by `C` and its binomial and sign evaluators are correct. -/
theorem bounded_directExpansion (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (c : Fin (n + 1) → ℤ)
    {C : ℤ} (hC : 0 ≤ C) (hc : ∀ k, |c k| ≤ C) :
    Bounded (directExpansion choose sign n c) (bernsteinBound n C) := by
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact abs_directCoefficient_le choose sign hchoose hsign n c hC hc j

/-- The common absolute bound for the affine list scaled by `E` and the direct
Bernstein-to-power list scaled by `S ^ n`. -/
def bernsteinEncodingBound (n : ℕ) (P C R S E : ℤ) : ℤ :=
  max (|E| * affineBound n P R) (|S| ^ n * bernsteinBound n C)

/-- The common bound on the scaled affine and Bernstein-to-power lists is nonnegative
when `P` and `C` are nonnegative and `R ≥ 1`. -/
theorem bernsteinEncodingBound_nonneg (n : ℕ) {P C R S E : ℤ}
    (hP : 0 ≤ P) (_hC : 0 ≤ C) (hR : 1 ≤ R) :
    0 ≤ bernsteinEncodingBound n P C R S E :=
  (mul_nonneg (abs_nonneg E) (affineBound_nonneg n hP hR)).trans (le_max_left _ _)

/-- For bounded input coefficients and affine parameters, a base strictly greater than
twice the common bound makes equality of the integer encodings imply equality of the scaled lists. -/
theorem scaled_eq_of_encoded_eq (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (p c : Fin (n + 1) → ℤ)
    {P C R A B S E b : ℤ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hp : ∀ k, |p k| ≤ P) (hc : ∀ k, |c k| ≤ C)
    (hA : |A| ≤ R) (hB : |B| ≤ R) (hS : |S| ≤ R)
    (hb : 2 * bernsteinEncodingBound n P C R S E < b)
    (heq : encoded b
      (scale E (affine n p A B S)) =
      encoded b (scale (S ^ n)
        (directExpansion choose sign n c))) :
    scale E (affine n p A B S) =
      scale (S ^ n) (directExpansion choose sign n c) := by
  apply eq_of_encoded_eq (bernsteinEncodingBound_nonneg n hP hC hR) hb
  · simp only [length_scale, affine,
      directExpansion, List.length_ofFn]
  · exact Bounded.mono (Bounded.scale (bounded_affine n p hP hR hp hA hB hS) E) (le_max_left _ _)
  · have h := Bounded.scale (bounded_directExpansion choose sign hchoose hsign n c hC hc) (S ^ n)
    rw [abs_pow] at h
    exact Bounded.mono h (le_max_right _ _)
  · exact heq

/-- For bounded input coefficients and affine parameters, a base `b` strictly greater
than twice the common bound makes equality of the two scaled homogeneous Horner evaluations imply
equality of the scaled coefficient lists. The evaluations are linear in the list length, using
`(A + B * b, S)` on the input power coefficients and `(b, 1 - b)` on the binomial-weighted
Bernstein coefficients. -/
theorem scaled_eq_of_homogeneous_eq (choose : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hchoose : ∀ n k, choose n k = Nat.fast_choose n k)
    (hsign : ∀ m, sign m = (-1) ^ m) (n : ℕ) (p c : Fin (n + 1) → ℤ)
    {P C R A B S E b : ℤ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hp : ∀ k, |p k| ≤ P) (hc : ∀ k, |c k| ≤ C)
    (hA : |A| ≤ R) (hB : |B| ≤ R) (hS : |S| ≤ R)
    (hb : 2 * bernsteinEncodingBound n P C R S E < b)
    (heq : E * Polynomial.homogeneousHorner (A + B * b) S (List.ofFn p) =
      S ^ n * Polynomial.homogeneousHorner b (1 - b)
        (List.ofFn (fun k ↦ c k * (choose n k : ℤ)))) :
    scale E (affine n p A B S) =
      scale (S ^ n) (directExpansion choose sign n c) := by
  apply scaled_eq_of_encoded_eq choose sign hchoose hsign n p c
    hP hC hR hp hc hA hB hS hb
  rw [encoded_scale, encoded_scale,
    encoded_affine_homogeneous,
    encoded_directExpansion_homogeneous choose sign hchoose hsign]
  exact heq

end Polynomial.Int
