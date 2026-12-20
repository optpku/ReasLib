/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.QuadraticOverLinear
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Analysis.Real.ExtendedSupInf
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# A simplex formula for the squared ℓ¹ norm

The squared ℓ¹ norm of a vector with a finite nonempty index type is the
minimum of the sum of quadratic-over-linear terms `xᵢ² / λᵢ` over the
standard simplex. The extended-real perspective sets the term to zero
when both coordinates vanish. The minimum is attained by weights
proportional to the absolute coordinates of the vector, or by the
uniform weights when the vector is zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The simplex minimizer for the squared `ℓ¹` variational objective: the uniform simplex
point at `x = 0`, and otherwise the vector of normalized absolute values. -/
def l1SquareVariationalOptimizer (x : EuclideanSpace ℝ ι) : ι → ℝ :=
  if x = 0 then
    fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  else
    fun j ↦ |x j| / EuclideanSpace.l1Norm x

/-- The optimizer has uniform coordinates at zero and normalized absolute coordinates elsewhere. -/
@[simp] theorem l1SquareVariationalOptimizer_apply (x : EuclideanSpace ℝ ι) (j : ι) :
    l1SquareVariationalOptimizer x j =
      if x = 0 then (Fintype.card ι : ℝ)⁻¹ else |x j| / EuclideanSpace.l1Norm x := by
  classical
  by_cases hx : x = 0 <;> simp [l1SquareVariationalOptimizer, hx]

/-- The normalized absolute-value optimizer lies in the standard simplex. -/
theorem l1SquareVariationalOptimizer_mem_stdSimplex (x : EuclideanSpace ℝ ι) :
    l1SquareVariationalOptimizer x ∈ standardSimplex ℝ ι := by
  by_cases hx : x = 0
  · -- In the zero branch the optimizer is the uniform simplex point.
    have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    rw [l1SquareVariationalOptimizer, ite_eq_left hx, standardSimplex]
    constructor
    · intro j
      exact inv_nonneg.mpr hcard_pos.le
    · simp [Finset.card_univ, hcard_pos.ne']
  · -- In the nonzero branch the optimizer is the normalized coordinatewise absolute value.
    have hnorm_pos : 0 < EuclideanSpace.l1Norm x := by
      apply norm_pos_iff.mpr
      intro hzero
      apply hx
      ext i
      have hi := congrArg (fun y : WithLp 1 (ι → ℝ) ↦ y.ofLp i) hzero
      simpa using hi
    rw [l1SquareVariationalOptimizer, ite_eq_right hx, standardSimplex]
    constructor
    · intro j
      exact div_nonneg (abs_nonneg _) hnorm_pos.le
    · calc
        ∑ j, |x j| / EuclideanSpace.l1Norm x = (∑ j, |x j|) / EuclideanSpace.l1Norm x := by
          rw [Finset.sum_div]
        _ = EuclideanSpace.l1Norm x / EuclideanSpace.l1Norm x := by
          rw [← EuclideanSpace.l1Norm_eq_sum_abs]
        _ = 1 := by
          exact div_self hnorm_pos.ne'

/-- Every simplex point yields a quadratic-over-linear sum at least the squared `ℓ¹` norm. -/
theorem sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex
    (x : EuclideanSpace ℝ ι) (lam : ι → ℝ) (hΔ : lam ∈ standardSimplex ℝ ι) :
    ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) ≤ ∑ j, quadratic_over_linear (x j, lam j) := by
  classical
  by_cases hbad : ∃ i, lam i = 0 ∧ x i ≠ 0
  · -- A zero weight on a nonzero coordinate forces one summand to be `⊤`, so the whole sum is `⊤`.
    rcases hbad with ⟨i, hlam_zero, hxi_ne⟩
    have hphi_top : quadratic_over_linear (x i, lam i) = ⊤ := by
      refine quadratic_over_linear_of_nonpos_of_ne_origin ?_ ?_
      · simpa [hlam_zero]
      · intro hpair
        have hxi_zero : x i = 0 := by
          simpa using congrArg Prod.fst hpair
        exact hxi_ne hxi_zero
    have hsum_top : ∑ j, quadratic_over_linear (x j, lam j) = ⊤ := by
      have hrest_ne_bot :
          Finset.sum (Finset.univ \ {i}) (fun j ↦ quadratic_over_linear (x j, lam j)) ≠ ⊥ := by
        intro hbot
        have hbot' :
            ∃ j ∈ Finset.univ \ {i}, quadratic_over_linear (x j, lam j) = (⊥ : EReal) := by
          simpa using!
            (WithBot.sum_eq_bot_iff
              (s := Finset.univ \ {i}) (f := fun j ↦ quadratic_over_linear (x j, lam j))).1 hbot
        rcases hbot' with ⟨j, hj, hjbot⟩
        exact quadratic_over_linear_ne_bot (x j) (lam j) hjbot
      rw [Finset.sum_eq_add_sum_sdiff_singleton
        (s := Finset.univ) (i := i) (f := fun j ↦ quadratic_over_linear (x j, lam j)) (by simp)]
      rw [hphi_top]
      simpa using EReal.top_add_of_ne_bot hrest_ne_bot
    calc
      ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) ≤ ⊤ := by simp
      _ = ∑ j, quadratic_over_linear (x j, lam j) := hsum_top.symm
  · -- On the positive support, apply the finite Cauchy–Schwarz inequality.
    have hzero_coord : ∀ i, lam i = 0 → x i = 0 := by
      intro i hlam_zero
      by_contra hxi_ne
      exact hbad ⟨i, hlam_zero, hxi_ne⟩
    set s : Finset ι := Finset.univ.filter (fun i ↦ 0 < lam i) with hs
    have hs_sum_one : Finset.sum s lam = 1 := by
      have hsum_zero :
          Finset.sum (Finset.univ.filter (fun i ↦ ¬ 0 < lam i)) lam = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hle : lam i ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hi).2
        have hnonneg : 0 ≤ lam i := hΔ.1 i
        linarith
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun i ↦ 0 < lam i) (f := lam)
      rw [← hs, hΔ.2, hsum_zero] at hsplit
      linarith
    have hs_abs_sum : Finset.sum s (fun i ↦ |x i|) = EuclideanSpace.l1Norm x := by
      rw [EuclideanSpace.l1Norm_eq_sum_abs]
      have hsum_zero :
          Finset.sum (Finset.univ.filter (fun i ↦ ¬ 0 < lam i)) (fun i ↦ |x i|) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hle : lam i ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hi).2
        have hnonneg : 0 ≤ lam i := hΔ.1 i
        have hlam_zero : lam i = 0 := by
          linarith
        simp [hzero_coord i hlam_zero]
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun i ↦ 0 < lam i) (f := fun i ↦ |x i|)
      rw [← hs, hsum_zero] at hsplit
      simpa using hsplit
    have hs_pos : ∀ i ∈ s, 0 < lam i := by
      intro i hi
      have hi' : i ∈ Finset.univ.filter (fun j ↦ 0 < lam j) := by
        simpa [hs] using hi
      exact (Finset.mem_filter.mp hi').2
    have hreal :
        EuclideanSpace.l1Norm x ^ (2 : ℕ) ≤ Finset.sum s (fun i ↦ x i ^ (2 : ℕ) / lam i) := by
      have hsq := Finset.sq_sum_div_le_sum_sq_div
        (s := s) (f := fun i ↦ |x i|) (g := lam) hs_pos
      have habs_sq :
          Finset.sum s (fun i ↦ |x i| ^ (2 : ℕ) / lam i) =
            Finset.sum s (fun i ↦ x i ^ (2 : ℕ) / lam i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [sq_abs]
      rw [hs_sum_one, div_one, hs_abs_sum] at hsq
      simpa [habs_sq] using hsq
    have hobjective_eq :
        ∑ j, quadratic_over_linear (x j, lam j) =
          ((Finset.sum s (fun j ↦ x j ^ (2 : ℕ) / lam j) : ℝ) : EReal) := by
      have hsplit :
          Finset.sum Finset.univ (fun j ↦ quadratic_over_linear (x j, lam j)) =
            Finset.sum s (fun j ↦ quadratic_over_linear (x j, lam j)) +
              Finset.sum (Finset.univ.filter (fun j ↦ ¬ 0 < lam j)) (fun j ↦ quadratic_over_linear (x j, lam j)) := by
        simpa [hs] using
          (Finset.sum_filter_add_sum_filter_not
            (s := Finset.univ) (p := fun j ↦ 0 < lam j)
            (f := fun j ↦ quadratic_over_linear (x j, lam j))).symm
      have hsum_zero :
          Finset.sum (Finset.univ.filter (fun j ↦ ¬ 0 < lam j)) (fun j ↦ quadratic_over_linear (x j, lam j)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        have hle : lam j ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hj).2
        have hnonneg : 0 ≤ lam j := hΔ.1 j
        have hlam_zero : lam j = 0 := by
          linarith
        simp [hzero_coord j hlam_zero, hlam_zero]
      calc
        ∑ j, quadratic_over_linear (x j, lam j) = Finset.sum s (fun j ↦ quadratic_over_linear (x j, lam j)) := by
          rw [hsplit, hsum_zero, add_zero]
        _ = Finset.sum s (fun j ↦ ((x j ^ (2 : ℕ) / lam j : ℝ) : EReal)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact quadratic_over_linear_of_pos (hs_pos j hj)
        _ = ((Finset.sum s (fun j ↦ x j ^ (2 : ℕ) / lam j) : ℝ) : EReal) := by
          simpa using (ereal_coe_finset_sum s (fun j ↦ x j ^ (2 : ℕ) / lam j)).symm
    -- Cast the real Cauchy--Schwarz lower bound into `EReal` and compare with the exact objective.
    have hrealE :
        ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) ≤
          ((Finset.sum s (fun i ↦ x i ^ (2 : ℕ) / lam i) : ℝ) : EReal) := by
      exact_mod_cast hreal
    calc
      ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) ≤
          ((Finset.sum s (fun i ↦ x i ^ (2 : ℕ) / lam i) : ℝ) : EReal) := hrealE
      _ = ∑ j, quadratic_over_linear (x j, lam j) := hobjective_eq.symm

/-- For nonzero `n`, dividing `x²` by `|x| / n` gives `|x| * n`. -/
private lemma sq_div_abs_div_eq_abs_mul {x n : ℝ} (hn : n ≠ 0) :
    x ^ (2 : ℕ) / (|x| / n) = |x| * n := by
  -- Split off the trivial zero case; otherwise clear denominators and use `|x|² = x²`.
  by_cases hx : x = 0
  · simp [hx]
  · have hax : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp [hn, hax]
    rw [← sq_abs]

/-- The quadratic-over-linear sum at the optimizer equals the squared `ℓ¹` norm. -/
theorem sum_quadratic_over_linear_at_l1SquareVariationalOptimizer (x : EuclideanSpace ℝ ι) :
    ∑ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) =
      ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) := by
  classical
  by_cases hx : x = 0
  · -- At the zero vector, every summand vanishes at the uniform simplex point.
    have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    have hterm : ∀ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) = 0 := by
      intro j
      have hxj : x j = 0 := by
        simpa using congrArg (fun y : EuclideanSpace ℝ ι ↦ y j) hx
      rw [l1SquareVariationalOptimizer, ite_eq_left hx, hxj,
        quadratic_over_linear_of_pos (inv_pos.mpr hcard_pos)]
      simp
    have hl1_zero : EuclideanSpace.l1Norm x = 0 := by
      rw [hx, EuclideanSpace.l1Norm_eq_sum_abs]
      simp
    calc
      ∑ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) = ∑ j, (0 : EReal) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact hterm j
      _ = ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) := by
        simp [hl1_zero]
  · -- Away from zero, each positive-branch summand simplifies to `|x_j| * EuclideanSpace.l1Norm x`.
    have hnorm_pos : 0 < EuclideanSpace.l1Norm x := by
      apply norm_pos_iff.mpr
      intro hzero
      apply hx
      ext i
      have hi := congrArg (fun y : WithLp 1 (ι → ℝ) ↦ y.ofLp i) hzero
      simpa using hi
    have hterm :
        ∀ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) = ((|x j| * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
      intro j
      by_cases hxj : x j = 0
      · rw [l1SquareVariationalOptimizer, ite_eq_right hx]
        simp [hxj]
      · have hj_pos : 0 < l1SquareVariationalOptimizer x j := by
          rw [l1SquareVariationalOptimizer, ite_eq_right hx]
          exact div_pos (abs_pos.mpr hxj) hnorm_pos
        rw [quadratic_over_linear_of_pos hj_pos]
        rw [l1SquareVariationalOptimizer, ite_eq_right hx]
        norm_num
        simpa using congrArg (fun t : ℝ ↦ (t : EReal))
          (sq_div_abs_div_eq_abs_mul hnorm_pos.ne')
    calc
      ∑ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) =
          ∑ j, ((|x j| * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            exact hterm j
      _ = ((∑ j, |x j| * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
            simpa using (ereal_coe_finset_sum Finset.univ (fun j ↦ |x j| * EuclideanSpace.l1Norm x)).symm
      _ = (((∑ j, |x j| : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
            congr 1
            rw [Finset.sum_mul]
      _ = ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) := by
            congr 1
            rw [EuclideanSpace.l1Norm_eq_sum_abs]
            ring

/-- The normalized absolute-value optimizer minimizes the quadratic-over-linear sum over the
standard simplex. -/
theorem l1SquareVariationalOptimizer_isMinOn (x : EuclideanSpace ℝ ι) :
    IsMinOn (fun lam : ι → ℝ ↦ ∑ j, quadratic_over_linear (x j, lam j))
      (standardSimplex ℝ ι) (l1SquareVariationalOptimizer x) := by
  intro lam hlam
  calc
    ∑ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) =
        ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) :=
      sum_quadratic_over_linear_at_l1SquareVariationalOptimizer x
    _ ≤ ∑ j, quadratic_over_linear (x j, lam j) :=
      sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex x lam hlam

/-- The infimum of the quadratic-over-linear sum over the standard simplex equals the squared
`ℓ¹` norm. -/
theorem l1SquareVariationalObjective_sInf_eq_sq_l1_norm (x : EuclideanSpace ℝ ι) :
    sInf ((fun lam : ι → ℝ ↦ ∑ j, quadratic_over_linear (x j, lam j)) '' (standardSimplex ℝ ι)) =
      ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) := by
  have hmem : l1SquareVariationalOptimizer x ∈ standardSimplex ℝ ι :=
    l1SquareVariationalOptimizer_mem_stdSimplex x
  have hmin :
      IsMinOn (fun lam : ι → ℝ ↦ ∑ j, quadratic_over_linear (x j, lam j)) (standardSimplex ℝ ι) (l1SquareVariationalOptimizer x) :=
    l1SquareVariationalOptimizer_isMinOn x
  -- Rewrite the infimum over the image set as an infimum over simplex points and evaluate it at the minimizer.
  rw [sInf_image]
  calc
    (⨅ a, ⨅ (_ : a ∈ standardSimplex ℝ ι), ∑ j, quadratic_over_linear (x j, a j)) = ∑ j, quadratic_over_linear (x j, l1SquareVariationalOptimizer x j) := by
      simpa [iInf_subtype] using IsMinOn.iInf_eq hmem hmin
    _ = ((EuclideanSpace.l1Norm x ^ (2 : ℕ) : ℝ) : EReal) :=
      sum_quadratic_over_linear_at_l1SquareVariationalOptimizer x
