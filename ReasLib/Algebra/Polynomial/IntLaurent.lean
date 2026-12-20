/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.IntCoefficients
public import ReasLib.Algebra.Polynomial.RatLaurent
public import ReasLib.Data.List.GetD
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Laurent expressions with integer numerators

`Polynomial.RatLaurent.ofIntCoefficients` assigns the coefficient `p_i / D`
to exponent `offset + i`. At a nonzero complex input `z`, the value is
Horner evaluation of the integer numerator list multiplied by `z^offset / D`.
The evaluation lemmas cover zero-padded addition, scaling, monomials, and
convolution with added offsets and multiplied denominators.

A symmetric exponent window can also be enumerated as zero followed by pairs
`j, -j` for positive `j`. The permutation lemmas relate the dense numerator
list to the corresponding paired Laurent terms.
-/

@[expose] public section

namespace Polynomial.RatLaurent

open ADMM.UnitCircle.LowerCertificate

/-- Convert ascending integer numerators to a rational Laurent list with a common denominator
and successive exponents starting at `offset`. -/
def ofIntCoefficients (offset : ℤ) (denominator : ℤ) : List ℤ → Laurent
  | [] => []
  | a :: p => (offset, (a : ℚ) / (denominator : ℚ)) :: ofIntCoefficients (offset + 1) denominator p

/-- At a nonzero complex point, the Laurent evaluation is the Horner value multiplied by
the offset power and divided by the common denominator. -/
theorem evaluate_ofIntCoefficients (offset denominator : ℤ) (p : List ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (ofIntCoefficients offset denominator p) z =
      z ^ offset / (denominator : ℂ) * Polynomial.Int.evaluate p z := by
  induction p generalizing offset with
  | nil => simp [ofIntCoefficients]
  | cons a p ih =>
    rw [ofIntCoefficients, evaluateLaurent_cons, ih, Polynomial.Int.evaluate_cons]
    simp only [Rat.cast_div, Rat.cast_intCast, zpow_add₀ hz, zpow_one]
    ring

/-- At a nonzero complex point, zero-padded addition at a common offset and denominator
evaluates to the sum of the Laurent values. -/
theorem evaluate_ofIntCoefficients_add (offset denominator : ℤ) (p q : List ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (ofIntCoefficients offset denominator (Polynomial.Int.add p q)) z =
      evaluateLaurent (ofIntCoefficients offset denominator p) z +
        evaluateLaurent (ofIntCoefficients offset denominator q) z := by
  simp only [evaluate_ofIntCoefficients _ _ _ hz, Polynomial.Int.evaluate_add]
  ring

/-- At a nonzero complex point, scaling the integer numerators scales the Laurent value. -/
theorem evaluate_ofIntCoefficients_scale (offset denominator a : ℤ) (p : List ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (ofIntCoefficients offset denominator (Polynomial.Int.scale a p)) z =
      (a : ℂ) * evaluateLaurent (ofIntCoefficients offset denominator p) z := by
  simp only [evaluate_ofIntCoefficients _ _ _ hz, Polynomial.Int.evaluate_scale]
  ring

/-- A numerator monomial at index `n` gives its coefficient divided by the common denominator
at any nonzero complex point after offset `-n`. -/
theorem evaluate_ofIntCoefficients_monomial (n : ℕ) (denominator a : ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (ofIntCoefficients (-(n : ℤ)) denominator (Polynomial.Int.monomial n a)) z =
      (a : ℂ) / (denominator : ℂ) := by
  rw [evaluate_ofIntCoefficients _ _ _ hz, Polynomial.Int.evaluate_monomial]
  have hp : z ^ (-(n : ℤ)) * z ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hz]
    simp
  calc
    _ = ((a : ℂ) / (denominator : ℂ)) * (z ^ (-(n : ℤ)) * z ^ n) := by ring
    _ = _ := by rw [hp, mul_one]

/-- At a nonzero complex point, integer convolution evaluates to the product of the Laurent
values when their offsets are added and their common denominators multiplied. -/
theorem evaluate_ofIntCoefficients_multiply (a b D E : ℤ) (p q : List ℤ)
    {z : ℂ} (hz : z ≠ 0) :
    evaluateLaurent (ofIntCoefficients (a + b) (D * E) (Polynomial.Int.multiply p q)) z =
      evaluateLaurent (ofIntCoefficients a D p) z *
        evaluateLaurent (ofIntCoefficients b E q) z := by
  simp only [evaluate_ofIntCoefficients _ _ _ hz, Polynomial.Int.evaluate_multiply,
    zpow_add₀ hz, _root_.Int.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exponents from `-n` to `n`, listed in increasing order. -/
def windowExponents (n : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin (2 * n + 1) ↦ (i.val : ℤ) - n)

/-- The exponent zero followed by each positive exponent up to `n` paired with its negative. -/
def pairedExponents (n : ℕ) : List ℤ :=
  0 :: (List.ofFn (fun i : Fin n ↦ [(i.val + 1 : ℤ), -(i.val + 1 : ℤ)])).flatten

/-- Every integer between `-n` and `n` belongs to the paired exponent list. -/
theorem mem_pairedExponents_of_bounds (n : ℕ) (j : ℤ)
    (hj : -(n : ℤ) ≤ j ∧ j ≤ n) : j ∈ pairedExponents n := by
  by_cases hzero : j = 0
  · simp [hzero, pairedExponents]
  · by_cases hpos : 0 < j
    · let k : Fin n := ⟨j.toNat - 1, by omega⟩
      have hk : (k.val + 1 : ℤ) = j := by dsimp [k]; omega
      apply List.mem_cons_of_mem 0
      apply List.mem_flatten.mpr
      refine ⟨[(k.val + 1 : ℤ), -(k.val + 1 : ℤ)],
        List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      simp [hk]
    · let k : Fin n := ⟨(-j).toNat - 1, by omega⟩
      have hk : -(k.val + 1 : ℤ) = j := by dsimp [k]; omega
      apply List.mem_cons_of_mem 0
      apply List.mem_flatten.mpr
      refine ⟨[(k.val + 1 : ℤ), -(k.val + 1 : ℤ)],
        List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      simp [hk]

/-- Enumerating the integers from `-n` to `n` in increasing order gives a permutation
of the list that starts with zero and pairs each positive exponent with its negative. -/
theorem windowExponents_perm_pairedExponents (n : ℕ) :
    (windowExponents n).Perm (pairedExponents n) := by
  have hnodup : (windowExponents n).Nodup := by
    unfold windowExponents
    apply List.nodup_ofFn_ofInjective
    intro i j hij
    apply Fin.ext
    change (i.val : ℤ) - n = (j.val : ℤ) - n at hij
    omega
  have hsub : windowExponents n ⊆ pairedExponents n := by
    intro j hj
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
    change (i.val : ℤ) - n = j at hi
    apply mem_pairedExponents_of_bounds
    have hib := i.isLt
    constructor <;> omega
  have hlen : (pairedExponents n).length = 2 * n + 1 := by
    have hblock (i : Fin n) : ([(i.val + 1 : ℤ), -(i.val + 1 : ℤ)] : List ℤ).length = 2 := rfl
    simp only [pairedExponents, List.length_cons, List.length_flatten, List.map_ofFn,
      Function.comp_def, hblock, List.ofFn_const, List.sum_replicate, smul_eq_mul]
    omega
  apply (hnodup.subperm hsub).perm_of_length_le
  rw [hlen]
  simpa only [windowExponents, List.length_ofFn] using (le_refl (2 * n + 1))

/-- The Laurent term at exponent `j` with numerator read at `(j + n).toNat`
and divided by the common denominator `D`. -/
def termOfNumerator (n : ℕ) (D : ℤ) (c : ℕ → ℤ) (j : ℤ) : ℤ × ℚ :=
  (j, (c (j + n).toNat : ℚ) / D)

/-- Mapping shifted numerator lookup over the increasing exponent window gives the
Laurent terms in ascending order of their numerator indices. -/
theorem map_windowExponents (n : ℕ) (D : ℤ) (c : ℕ → ℤ) :
    (windowExponents n).map (termOfNumerator n D c) =
      List.ofFn (fun i : Fin (2 * n + 1) ↦
        ((i.val : ℤ) - n, (c i : ℚ) / D)) := by
  simp only [windowExponents, List.map_ofFn, Function.comp_def, termOfNumerator,
    sub_add_cancel, _root_.Int.toNat_natCast]

/-- Mapping shifted numerator lookup over the paired exponents gives the central
coefficient followed by the paired positive and negative coefficients. -/
theorem map_pairedExponents (n : ℕ) (D : ℤ) (c : ℕ → ℤ) :
    (pairedExponents n).map (termOfNumerator n D c) =
      pairedLaurent n ((c n : ℚ) / D)
        (fun i ↦ (c (i.val + n + 1) : ℚ) / D)
        (fun i ↦ (c (n - 1 - i.val) : ℚ) / D) := by
  simp only [pairedExponents, pairedLaurent, List.map_cons, termOfNumerator,
    zero_add, _root_.Int.toNat_natCast, List.map_flatten, List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have hp : (i.val + 1 : ℤ) + n = ((i.val + n + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have hm : -(i.val + 1 : ℤ) + n = ((n - 1 - i.val : ℕ) : ℤ) := by
    have hi := i.isLt
    omega
  simp only [List.map_nil, hp, hm, _root_.Int.toNat_natCast]

/-- Converting a finite function of integer numerators gives the Laurent terms with
exponents `offset + i` and coefficients `c i / D` in index order. -/
theorem ofIntCoefficients_ofFn (n : ℕ) (offset D : ℤ) (c : Fin n → ℤ) :
    ofIntCoefficients offset D (List.ofFn c) =
      List.ofFn (fun i : Fin n ↦ (offset + (i.val : ℤ), (c i : ℚ) / D)) := by
  induction n generalizing offset with
  | zero => simp [ofIntCoefficients]
  | succ n ih =>
    rw [List.ofFn_succ, ofIntCoefficients, List.ofFn_succ]
    simp only [Fin.val_zero, _root_.Int.natCast_zero, add_zero]
    congr 1
    rw [ih]
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ, _root_.Int.natCast_add, _root_.Int.natCast_one]
    congr 1
    ring

/-- A dense list of integer numerators on a symmetric exponent window can be
regrouped into positive and negative exponent pairs. The supplied permutation
of exponents determines the regrouping, and agreement with the in-bounds
lookups retains the exact numerators. -/
theorem ofIntCoefficients_perm_pairedLaurent (n : ℕ) (D : ℤ) (p : List ℤ)
    (hp : p.length = 2 * n + 1) (c : ℕ → ℤ)
    (hc : ∀ i < 2 * n + 1, p.getD i 0 = c i)
    (hperm : (windowExponents n).Perm (pairedExponents n)) :
    (ofIntCoefficients (-(n : ℤ)) D p).Perm
      (pairedLaurent n ((c n : ℚ) / D)
        (fun i ↦ (c (i.val + n + 1) : ℚ) / D)
        (fun i ↦ (c (n - 1 - i.val) : ℚ) / D)) := by
  rw [List.eq_ofFn_of_getD p (2 * n + 1) hp c hc, ofIntCoefficients_ofFn]
  have hd : (List.ofFn (fun i : Fin (2 * n + 1) ↦
      (-(n : ℤ) + (i.val : ℤ), (c i : ℚ) / D))) =
        (windowExponents n).map (termOfNumerator n D c) := by
    rw [map_windowExponents]
    congr 1
    funext i
    congr 1
    ring
  rw [hd, ← map_pairedExponents]
  exact hperm.map (termOfNumerator n D c)

end Polynomial.RatLaurent
