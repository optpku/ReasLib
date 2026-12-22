/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Farkas
public import ReasLib.Data.EReal.FiniteSum
import Mathlib.Data.EReal.BigOperators
import Mathlib

/-!
# Farkas certificates in row form

A positive uniform lower bound for a nonnegative weighted sum of affine row
residuals forces the weighted sum of the coefficient rows to vanish and the
weighted sum of the right-hand sides to be negative. The module converts
extended-real bounds on these finite sums to real inequalities and
characterizes infeasibility of a finite real row system in terms of the
resulting certificate.
-/

public section

namespace Matrix

/-- Helper for Theorem 22.1: convert the `EReal` dual margin inequality from Theorem 21.4
into an ordinary real inequality over the finite support. -/
lemma real_margin_of_ereal_margin
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ)
    (lam : Fin m →₀ ℝ) (ε : ℝ)
    (hmargin : ∀ x : Fin n → ℝ,
      ((ε : ℝ) : EReal) ≤
        Finset.sum lam.support
          (fun i => ((lam i : ℝ) : EReal) * ((((dotProduct (a i) x - α i : ℝ)) : EReal)))) :
    ∀ x : Fin n → ℝ,
      ε ≤ Finset.sum lam.support (fun i => lam i * (dotProduct (a i) x - α i)) := by
  intro x
  -- Rewrite the `EReal` weighted sum as the coercion of a real-valued weighted sum.
  have hsumE :
      Finset.sum lam.support
          (fun i => ((lam i : ℝ) : EReal) * ((((dotProduct (a i) x - α i : ℝ)) : EReal))) =
        (((Finset.sum lam.support
            (fun i => lam i * (dotProduct (a i) x - α i)) : ℝ)) : EReal) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [EReal.coe_mul]
  -- After the coercion rewrite, `exact_mod_cast` returns to the real inequality.
  have hx := hmargin x
  rw [hsumE] at hx
  exact_mod_cast hx

/-- Helper for Theorem 22.1: a dual margin certificate for the affine family yields the
classical nonnegative linear multiplier certificate. -/
lemma exists_row_certificate_of_uniform_margin
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ)
    (lam : Fin m →₀ ℝ) (ε : ℝ)
    (hlamNonneg : ∀ i : Fin m, 0 ≤ lam i)
    (hε : 0 < ε)
    (hmargin : ∀ x : Fin n → ℝ,
      ε ≤ Finset.sum lam.support (fun i => lam i * (dotProduct (a i) x - α i))) :
    ∃ l : Fin m → ℝ, 0 ≤ l ∧ (∑ i, l i • a i) = 0 ∧ (∑ i, l i * α i) < 0 := by
  let s : Fin n → ℝ := Finset.sum lam.support (fun i => lam i • a i)
  let c : ℝ := Finset.sum lam.support (fun i => lam i * α i)
  -- Package the weighted linear terms as a single dot product against the summed normal.
  have hsum_dot : ∀ x : Fin n → ℝ,
      Finset.sum lam.support (fun i => lam i * dotProduct (a i) x) = dotProduct s x := by
    intro x
    calc
      Finset.sum lam.support (fun i => lam i * dotProduct (a i) x)
          = Finset.sum lam.support (fun i => dotProduct (lam i • a i) x) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [smul_eq_mul]
      _ = dotProduct (Finset.sum lam.support (fun i => lam i • a i)) x := by
            symm
            simpa using
              (sum_dotProduct (s := lam.support) (u := fun i => lam i • a i) (v := x))
      _ = dotProduct s x := by
            rfl
  -- The support sum is therefore an affine function `x ↦ ⟪s,x⟫ - c`.
  have hsum_margin : ∀ x : Fin n → ℝ,
      Finset.sum lam.support (fun i => lam i * (dotProduct (a i) x - α i)) =
        dotProduct s x - c := by
    intro x
    calc
      Finset.sum lam.support (fun i => lam i * (dotProduct (a i) x - α i))
          = Finset.sum lam.support (fun i => (lam i * dotProduct (a i) x) - (lam i * α i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
      _ = Finset.sum lam.support (fun i => lam i * dotProduct (a i) x) -
            Finset.sum lam.support (fun i => lam i * α i) := by
              rw [Finset.sum_sub_distrib]
      _ = dotProduct s x - c := by
            simp [hsum_dot, c]
  -- Evaluating at `x = 0` forces the scalar part to be strictly negative.
  have hc_neg : c < 0 := by
    have h0 := hmargin 0
    rw [hsum_margin 0] at h0
    simp [c] at h0
    linarith
  -- If the summed normal were nonzero, evaluating on a suitable multiple of itself would
  -- violate the global lower bound. Hence the summed normal must vanish.
  have hs_zero : s = 0 := by
    by_contra hs_ne
    have hss_ne : dotProduct s s ≠ 0 := by
      intro hzero
      exact hs_ne ((dotProduct_self_eq_zero (v := s)).1 hzero)
    let t : ℝ := (c + ε - 1) / dotProduct s s
    have ht_eval := hmargin (t • s)
    rw [hsum_margin (t • s)] at ht_eval
    have hdot_t : dotProduct s (t • s) - c = ε - 1 := by
      calc
        dotProduct s (t • s) - c = t * dotProduct s s - c := by
          simp
        _ = ε - 1 := by
              dsimp [t]
              field_simp [hss_ne]
              ring
    rw [hdot_t] at ht_eval
    linarith
  -- Finally, expand the `Finsupp` support sums back to finite-type sums over `Fin m`.
  have hsupport_vec_to_univ : s = ∑ i : Fin m, lam i • a i := by
    calc
      s = Finset.sum lam.support (fun i => lam i • a i) := by
            rfl
      _ = lam.sum (fun i coeff => coeff • a i) := by
            rfl
      _ = ∑ i : Fin m, lam i • a i := by
            simpa using
              (Finsupp.sum_fintype lam (fun i coeff => coeff • a i) (by intro i; simp))
  have hsupport_scalar_to_univ : c = ∑ i : Fin m, lam i * α i := by
    calc
      c = Finset.sum lam.support (fun i => lam i * α i) := by
            rfl
      _ = lam.sum (fun i coeff => coeff * α i) := by
            rfl
      _ = ∑ i : Fin m, lam i * α i := by
            simpa using
              (Finsupp.sum_fintype lam (fun i coeff => coeff * α i) (by intro i; simp))
  refine ⟨fun i => lam i, ?_, ?_, ?_⟩
  · intro i
    exact hlamNonneg i
  · simpa [hsupport_vec_to_univ] using hs_zero
  · simpa [hsupport_scalar_to_univ] using hc_neg

/-- Helper for Theorem 22.1: a feasible point and a negative nonnegative-multiplier
certificate cannot coexist. -/
lemma false_of_feasible_of_negative_row_certificate
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ i : Fin m, dotProduct (a i) x ≤ α i)
    {l : Fin m → ℝ}
    (hl_nonneg : 0 ≤ l)
    (hsum_zero : (∑ i, l i • a i) = 0)
    (hscalar_neg : (∑ i, l i * α i) < 0) : False := by
  -- Multiply each inequality by the corresponding nonnegative coefficient and sum.
  have hweighted :
      ∑ i : Fin m, l i * dotProduct (a i) x ≤ ∑ i : Fin m, l i * α i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hx i) (hl_nonneg i)
  -- The left-hand sum is the dot product against the certificate's summed normal.
  have hdot_sum :
      ∑ i : Fin m, l i * dotProduct (a i) x = dotProduct (∑ i : Fin m, l i • a i) x := by
    calc
      ∑ i : Fin m, l i * dotProduct (a i) x
          = ∑ i : Fin m, dotProduct (l i • a i) x := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [smul_eq_mul]
      _ = dotProduct (∑ i : Fin m, l i • a i) x := by
            symm
            simpa using
              (sum_dotProduct (s := (Finset.univ : Finset (Fin m)))
                (u := fun i => l i • a i) (v := x))
  -- The vanishing normal sum turns the weighted left side into `0`, contradicting negativity.
  have hscalar_nonneg : 0 ≤ ∑ i : Fin m, l i * α i := by
    have hleft_nonneg : 0 ≤ ∑ i : Fin m, l i * dotProduct (a i) x := by
      rw [hdot_sum, hsum_zero]
      simp
    exact le_trans hleft_nonneg hweighted
  linarith

/-- Nonnegative row multipliers characterize infeasibility for a finite family of inequalities. -/
theorem infeasible_iff_exists_nonneg_row_certificate
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℝ) (b : ι → ℝ) :
    (¬ ∃ x : κ → ℝ, ∀ i, dotProduct (a i) x ≤ b i) ↔
      ∃ l : ι → ℝ, 0 ≤ l ∧ (∑ i, l i • a i) = 0 ∧ (∑ i, l i * b i) < 0 := by
  change (¬ ∃ x : κ → ℝ, a *ᵥ x ≤ b) ↔ _
  rw [farkas_lemma_linear_inequalities a b]
  have rows (l : ι → ℝ) : l ᵥ* a = ∑ i, l i • a i := by
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  constructor
  · rintro ⟨l, cert⟩
    exact ⟨l, cert.nonneg, (rows l).symm.trans cert.annihilates, cert.negative_rhs⟩
  · rintro ⟨l, hnonneg, hrows, hrhs⟩
    exact ⟨l, hnonneg, (rows l).trans hrows, hrhs⟩

end Matrix
