/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
public import ReasLib.Analysis.Convex.ExtremeRay
public import ReasLib.Analysis.Convex.MinimalFace
import ReasLib.Analysis.Convex.ExtremePoints
import ReasLib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active rows at extreme points and rays

A feasible point of a real matrix polyhedron with `n` columns is
extreme exactly when it has `n` linearly independent tight rows.
For a nonzero feasible direction in a homogeneous cone with zero
lineality, the corresponding extreme-ray criterion requires `n - 1`
linearly independent rows that annihilate the direction.

Coordinate slices and a slice normalized by the sum of the rows relate
extreme directions to extreme points. The module also characterizes
extreme rays through conic decompositions and gives the independent-row
criterion for extreme recession rays of pointed polyhedra.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Chapter 3.
-/

public section

open scoped Matrix Pointwise

namespace Matrix

/-- Augment a homogeneous system `A *ᵥ x ≤ 0` with two slice rows that
fix one coordinate `x j = r j`. -/
@[expose] def coneCoordinateSliceMatrix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    Matrix (Fin (m + 2)) (Fin n) ℝ :=
  fun i ↦
    Fin.cases
      (Pi.single j (1 : ℝ))
      (fun i' ↦ Fin.cases (Pi.single j (-1 : ℝ)) (fun i'' ↦ A i'') i')
      i

/-- Right-hand side for the coordinate slice through `r`. -/
@[expose] def coneCoordinateSliceRhs
    {m n : ℕ}
    (r : Fin n → ℝ)
    (j : Fin n) :
    Fin (m + 2) → ℝ :=
  fun i ↦
    Fin.cases (r j)
      (fun i' ↦ Fin.cases (-r j) (fun _ ↦ (0 : ℝ)) i')
      i

/-- Every non-auxiliary slice row is an original row of `A`. -/
lemma coneCoordinateSliceMatrix_tail_row
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n)
    (i : Fin m) :
    coneCoordinateSliceMatrix A j i.succ.succ = A i := by
  ext k
  simp [coneCoordinateSliceMatrix]

/-- Every non-auxiliary slice right-hand-side entry is `0`. -/
lemma coneCoordinateSliceRhs_tail_row
    {m n : ℕ}
    (r : Fin n → ℝ)
    (j : Fin n)
    (i : Fin m) :
    coneCoordinateSliceRhs r j i.succ.succ = 0 := by
  simp [coneCoordinateSliceRhs]

/-- A slice-row index distinct from the two auxiliary rows must come
from the original tail block. -/
private lemma exists_tail_index_of_ne_auxiliary_slice_row
    {m : ℕ}
    {p : Fin (m + 2)}
    (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    ∃ i : Fin m, p = i.succ.succ := by
  rcases p with ⟨k, hk⟩
  cases k with
  | zero =>
      exact False.elim (hp0 rfl)
  | succ k =>
      cases k with
      | zero =>
          exact False.elim (hp1 rfl)
      | succ k =>
          refine ⟨⟨k, by omega⟩, rfl⟩

/-- The two auxiliary slice rows are negatives of each other, so they
cannot both appear in a linearly independent family. -/
private lemma not_linearIndependent_auxiliary_slice_rows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    ¬ LinearIndependent ℝ
      (![coneCoordinateSliceMatrix A j 0, coneCoordinateSliceMatrix A j 1] :
        Fin 2 → Fin n → ℝ) := by
  intro hlin
  have hrow0 : coneCoordinateSliceMatrix A j 0 = Pi.single j (1 : ℝ) := rfl
  have hrow1 : coneCoordinateSliceMatrix A j 1 = Pi.single j (-1 : ℝ) := rfl
  have hsum :
      ∑ i : Fin 2,
          ((![1, 1] : Fin 2 → ℝ) i) •
            (![coneCoordinateSliceMatrix A j 0, coneCoordinateSliceMatrix A j 1] :
              Fin 2 → Fin n → ℝ) i = 0 := by
    ext k
    rw [Fin.sum_univ_two]
    by_cases hk : k = j
    · subst hk
      simp [hrow0, hrow1, Pi.single_apply]
    · simp [hrow0, hrow1, Pi.single_apply, hk]
  have hcoeff_zero :=
    (Fintype.linearIndependent_iff.mp hlin) (![1, 1] : Fin 2 → ℝ) hsum
  have h0 : ((![1, 1] : Fin 2 → ℝ) 0) = 0 := hcoeff_zero 0
  norm_num at h0

/-- Membership in the coordinate slice is exactly membership in the
matrix cone together with the fixed-coordinate equation `x j = r j`. -/
lemma mem_coneCoordinateSlice_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin n → ℝ)
    (j : Fin n)
    {x : Fin n → ℝ} :
    x ∈ primal_feasible_region (coneCoordinateSliceMatrix A j) (coneCoordinateSliceRhs r j) ↔
      x ∈ primal_feasible_region A 0 ∧ x j = r j := by
  have hrow0 : coneCoordinateSliceMatrix A j 0 = Pi.single j (1 : ℝ) := rfl
  have hrow1 : coneCoordinateSliceMatrix A j 1 = Pi.single j (-1 : ℝ) := rfl
  have hrhs0 : coneCoordinateSliceRhs r j (0 : Fin (m + 2)) = r j := by
    simp [coneCoordinateSliceRhs]
  have hrhs1 : coneCoordinateSliceRhs r j (1 : Fin (m + 2)) = -r j := by
    cases m <;> rfl
  rw [mem_primal_feasible_region_iff, mem_primal_feasible_region_iff]
  constructor
  · intro hx
    constructor
    · intro i
      simpa [Matrix.mulVec, coneCoordinateSliceMatrix_tail_row, coneCoordinateSliceRhs_tail_row]
        using hx i.succ.succ
    · have hleft : x j ≤ r j := by
        have hleft_raw :
            (coneCoordinateSliceMatrix A j *ᵥ x) 0 ≤ coneCoordinateSliceRhs r j 0 := hx 0
        change (coneCoordinateSliceMatrix A j 0) ⬝ᵥ x ≤ coneCoordinateSliceRhs r j 0 at hleft_raw
        rw [hrow0, hrhs0, dotProduct] at hleft_raw
        simpa [Pi.single_apply] using hleft_raw
      have hright : -x j ≤ -r j := by
        have hright_raw :
            (coneCoordinateSliceMatrix A j *ᵥ x) 1 ≤ coneCoordinateSliceRhs r j 1 := hx 1
        change (coneCoordinateSliceMatrix A j 1) ⬝ᵥ x ≤ coneCoordinateSliceRhs r j 1 at hright_raw
        rw [hrow1, hrhs1, dotProduct] at hright_raw
        simpa [Pi.single_apply] using hright_raw
      linarith
  · rintro ⟨hx_cone, hxj⟩
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      change (coneCoordinateSliceMatrix A j 0) ⬝ᵥ x ≤ coneCoordinateSliceRhs r j 0
      rw [hrow0, hrhs0, dotProduct]
      simpa [Pi.single_apply, hxj]
    · by_cases hi1 : i = 1
      · subst hi1
        change (coneCoordinateSliceMatrix A j 1) ⬝ᵥ x ≤ coneCoordinateSliceRhs r j 1
        rw [hrow1, hrhs1, dotProduct]
        simpa [Pi.single_apply, hxj]
      · rcases exists_tail_index_of_ne_auxiliary_slice_row hi0 hi1 with ⟨i', rfl⟩
        simpa [Matrix.mulVec, coneCoordinateSliceMatrix_tail_row, coneCoordinateSliceRhs_tail_row]
          using hx_cone i'

/-- An extreme ray generator belongs to its coordinate slice. -/
lemma extremeRay_mem_coneCoordinateSlice
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfPolyhedron (primal_feasible_region A b) r)
    (j : Fin n) :
    r ∈ primal_feasible_region (coneCoordinateSliceMatrix A j) (coneCoordinateSliceRhs r j) := by
  have hr_mem_recession : r ∈ recessionCone ℝ (primal_feasible_region A b) :=
    isExtremeRayOfPolyhedron_mem_recessionCone hr
  rw [mem_coneCoordinateSlice_iff]
  constructor
  · rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty] at hr_mem_recession
    exact hr_mem_recession
  · rfl

/-- Inside a coordinate slice, any point on the singleton ray through
`r` must equal `r` once the chosen coordinate is nonzero. -/
private lemma eq_of_mem_coneCoordinateSlice_and_mem_singletonRayHull
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {r x : Fin n → ℝ}
    (j : Fin n)
    (hrj : r j ≠ 0)
    (hx_slice :
      x ∈ primal_feasible_region (coneCoordinateSliceMatrix A j) (coneCoordinateSliceRhs r j))
    (hx_ray : x ∈ (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) :
    x = r := by
  change x ∈ Conic.ray ℝ r at hx_ray
  rcases Conic.mem_ray_iff.mp hx_ray with ⟨μ, hμ, rfl⟩
  have hcoord : μ * r j = r j := by
    simpa using (mem_coneCoordinateSlice_iff A r j).mp hx_slice |>.2
  have hmu_eq : μ = 1 := by
    have hmul_zero : (μ - 1) * r j = 0 := by
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_right hrj))
  simp [hmu_eq]

/-- An extreme point of `primal_feasible_region A b` is cut out by `n`
active linearly independent rows. -/
lemma exists_independent_active_rows_of_extremePoint
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {xbar : Fin n → ℝ}
    (hxbar : xbar ∈ primal_feasible_region A b)
    (hxbar_extreme : xbar ∈ (primal_feasible_region A b).extremePoints ℝ) :
    ∃ I : Fin n ↪ Fin m,
      (∀ i : Fin n, (A *ᵥ xbar) (I i) = b (I i)) ∧
        LinearIndependent ℝ (fun i : Fin n ↦ A (I i)) := by
  classical
  let activeRows : Set (Fin n → ℝ) :=
    Set.range fun i : {i // (A *ᵥ xbar) i = b i} ↦ A i.1
  have hspan : Submodule.span ℝ activeRows = ⊤ := by
    by_contra hspan_ne
    let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ activeRows
    have hKlt : K < ⊤ := lt_of_le_of_ne le_top hspan_ne
    obtain ⟨φ, hφ_ne, hKker⟩ := Submodule.exists_le_ker_of_lt_top K hKlt
    let r : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm φ
    have hr_ne : r ≠ 0 := by
      intro hr
      apply hφ_ne
      simpa [r, hr] using ((dotProductEquiv ℝ (Fin n)).apply_symm_apply φ).symm
    have hactive_eval : ∀ i : Fin m, (A *ᵥ xbar) i = b i → (A *ᵥ r) i = 0 := by
      intro i hi
      have hAi_mem : A i ∈ K := by
        refine Submodule.subset_span ?_
        exact ⟨⟨i, hi⟩, rfl⟩
      have hφAi : φ (A i) = 0 := by
        simpa using hKker hAi_mem
      have hφr : (dotProductEquiv ℝ (Fin n)) r = φ := by
        simp [r]
      have hdot : dotProduct r (A i) = 0 := by
        simpa [hφAi] using congrArg (fun f : Module.Dual ℝ (Fin n → ℝ) ↦ f (A i)) hφr
      have hrowdot : dotProduct (A i) r = 0 := by
        simpa [dotProduct_comm] using hdot
      simpa [Matrix.mulVec, dotProduct] using hrowdot
    let δ : Fin m → ℝ := fun i ↦
      if hi : (A *ᵥ xbar) i = b i then 1
      else if hzero : (A *ᵥ r) i = 0 then 1
      else (b i - (A *ᵥ xbar) i) / |(A *ᵥ r) i|
    have hδ_pos : ∀ i : Fin m, 0 < δ i := by
      intro i
      by_cases hi : (A *ᵥ xbar) i = b i
      · simp [δ, hi]
      · by_cases hzero : (A *ᵥ r) i = 0
        · simp [δ, hi, hzero]
        · have hlt : (A *ᵥ xbar) i < b i := lt_of_le_of_ne (hxbar i) hi
          have hnum : 0 < b i - (A *ᵥ xbar) i := sub_pos.mpr hlt
          have hden : 0 < |(A *ᵥ r) i| := abs_pos.mpr hzero
          simp [δ, hi, hzero, div_pos hnum hden]
    let δs : Finset ℝ := insert 1 (Finset.univ.image δ)
    let ε : ℝ := δs.min' (by simp [δs]) / 2
    have hmin_pos : 0 < δs.min' (by simp [δs]) := by
      have hmin_mem : δs.min' (by simp [δs]) ∈ δs := Finset.min'_mem _ _
      rcases Finset.mem_insert.mp hmin_mem with h1 | himage
      · simpa [h1]
      · rcases Finset.mem_image.mp himage with ⟨i, _, hi⟩
        rw [← hi]
        exact hδ_pos i
    have hε_pos : 0 < ε := half_pos hmin_pos
    have hε_le : ∀ i : Fin m, ε ≤ δ i := by
      intro i
      have hmin_le : δs.min' (by simp [δs]) ≤ δ i := by
        apply Finset.min'_le
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      have hhalf_le : δs.min' (by simp [δs]) / 2 ≤ δs.min' (by simp [δs]) := by
        linarith
      exact hhalf_le.trans hmin_le
    have hperturb_eval (σ : ℝ) (i : Fin m) :
        (A *ᵥ (xbar + σ • r)) i = (A *ᵥ xbar) i + σ * (A *ᵥ r) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp
    have hperturb_mem : ∀ {σ : ℝ}, |σ| ≤ ε → xbar + σ • r ∈ primal_feasible_region A b := by
      intro σ hσ
      rw [mem_primal_feasible_region_iff]
      intro i
      by_cases hi : (A *ᵥ xbar) i = b i
      · calc
          (A *ᵥ (xbar + σ • r)) i = (A *ᵥ xbar) i + σ * (A *ᵥ r) i := hperturb_eval σ i
          _ = b i := by simp [hi, hactive_eval i hi]
          _ ≤ b i := le_rfl
      · by_cases hzero : (A *ᵥ r) i = 0
        · calc
            (A *ᵥ (xbar + σ • r)) i = (A *ᵥ xbar) i + σ * (A *ᵥ r) i := hperturb_eval σ i
            _ = (A *ᵥ xbar) i := by simp [hzero]
            _ ≤ b i := hxbar i
        · have hσ_bound : |σ| ≤ (b i - (A *ᵥ xbar) i) / |(A *ᵥ r) i| := by
            calc
              |σ| ≤ ε := hσ
              _ ≤ δ i := hε_le i
              _ = (b i - (A *ᵥ xbar) i) / |(A *ᵥ r) i| := by simp [δ, hi, hzero]
          have hden : 0 < |(A *ᵥ r) i| := abs_pos.mpr hzero
          have hmul_le :
              |σ| * |(A *ᵥ r) i| ≤ b i - (A *ᵥ xbar) i := by
            have hmul := mul_le_mul_of_nonneg_right hσ_bound hden.le
            have hcancel :
                ((b i - (A *ᵥ xbar) i) / |(A *ᵥ r) i|) * |(A *ᵥ r) i| =
                  b i - (A *ᵥ xbar) i := by
              field_simp [hden.ne']
            simpa [hcancel] using hmul
          have habs_le : |σ * (A *ᵥ r) i| ≤ b i - (A *ᵥ xbar) i := by
            simpa [abs_mul] using hmul_le
          have hterm_le : σ * (A *ᵥ r) i ≤ b i - (A *ᵥ xbar) i := by
            exact (le_abs_self _).trans habs_le
          calc
            (A *ᵥ (xbar + σ • r)) i = (A *ᵥ xbar) i + σ * (A *ᵥ r) i := hperturb_eval σ i
            _ ≤ b i := by linarith
    let xMinus : Fin n → ℝ := xbar - ε • r
    let xPlus : Fin n → ℝ := xbar + ε • r
    have hxMinus : xMinus ∈ primal_feasible_region A b := by
      have hneg : |(-ε : ℝ)| ≤ ε := by simpa [abs_of_nonneg hε_pos.le]
      simpa [xMinus, sub_eq_add_neg] using (hperturb_mem (σ := -ε) hneg)
    have hxPlus : xPlus ∈ primal_feasible_region A b := by
      have hpos : |(ε : ℝ)| ≤ ε := by simpa [abs_of_nonneg hε_pos.le]
      simpa [xPlus] using (hperturb_mem (σ := ε) hpos)
    have hxMinus_ne : xMinus ≠ xbar := by
      intro hEq
      have hsmul : ε • r = 0 := sub_eq_self.mp hEq
      exact hr_ne ((smul_eq_zero.mp hsmul).resolve_left (ne_of_gt hε_pos))
    have hxPlus_ne : xPlus ≠ xbar := by
      intro hEq
      have hsmul : ε • r = 0 := by
        have := congrArg (fun u : Fin n → ℝ ↦ u - xbar) hEq
        simpa [xPlus, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      exact hr_ne ((smul_eq_zero.mp hsmul).resolve_left (ne_of_gt hε_pos))
    have hxbar_segment : xbar ∈ segment ℝ xMinus xPlus := by
      simpa [xMinus, xPlus] using (mem_segment_sub_add (𝕜 := ℝ) xbar (ε • r))
    have hxbar_open : xbar ∈ openSegment ℝ xMinus xPlus := by
      exact mem_openSegment_of_ne_left_right hxMinus_ne hxPlus_ne hxbar_segment
    have hxext := (mem_extremePoints_iff_left).mp hxbar_extreme
    exact hxMinus_ne (hxext.2 xMinus hxMinus xPlus hxPlus hxbar_open)
  have hdim : Module.finrank ℝ ↥(Submodule.span ℝ activeRows) = n := by
    rw [hspan]
    simpa using (Module.finrank_fin_fun ℝ (n := n))
  obtain ⟨g, hg_mem, _hg_span, hg_linear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ activeRows
  let e : Fin (Module.finrank ℝ ↥(Submodule.span ℝ activeRows)) ≃ Fin n :=
    (Fin.castOrderIso hdim).toEquiv
  let rows : Fin n → Fin n → ℝ := fun i ↦ g (e.symm i)
  have hrows_mem : ∀ i : Fin n, rows i ∈ activeRows := by
    intro i
    exact hg_mem (e.symm i)
  have hrows_linear : LinearIndependent ℝ rows := by
    exact (linearIndependent_equiv e.symm).2 hg_linear
  have hrows_mem' :
      ∀ i : Fin n, ∃ j : {j // (A *ᵥ xbar) j = b j}, A j.1 = rows i := by
    intro i
    simpa [activeRows] using hrows_mem i
  let chosen : Fin n → {j // (A *ᵥ xbar) j = b j} :=
    fun i ↦ Classical.choose (hrows_mem' i)
  have hchosen_row : ∀ i : Fin n, A (chosen i).1 = rows i := by
    intro i
    exact Classical.choose_spec (hrows_mem' i)
  have hchosen_injective : Function.Injective fun i : Fin n ↦ (chosen i).1 := by
    intro i j hij
    apply hrows_linear.injective
    calc
      rows i = A (chosen i).1 := (hchosen_row i).symm
      _ = A (chosen j).1 := by simpa [hij]
      _ = rows j := hchosen_row j
  let I : Fin n ↪ Fin m := ⟨fun i ↦ (chosen i).1, hchosen_injective⟩
  refine ⟨I, ?_, ?_⟩
  · intro i
    exact (chosen i).2
  · have hrows :
        (fun i : Fin n ↦ A (I i)) = rows := by
        funext i
        exact hchosen_row i
    simpa [hrows] using hrows_linear

/-- A singleton minimal face of a finite real matrix inequality system has `n` distinct
tight constraints with linearly independent rows, where `n` is the number of columns. -/
theorem exists_independent_active_rows_of_singleton_minimalFace
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {xbar : Fin n → ℝ}
    (hmin : IsMinimalFaceOf ℝ (primal_feasible_region A b) {xbar}) :
    ∃ I : Fin n ↪ Fin m,
      (∀ i : Fin n, (A *ᵥ xbar) (I i) = b (I i)) ∧
        LinearIndependent ℝ (fun i : Fin n ↦ A (I i)) := by
  have hxext := (isMinimalFaceOf_singleton_iff_mem_extremePoints ℝ).mp hmin
  exact exists_independent_active_rows_of_extremePoint A b (extremePoints_subset hxext) hxext

/-- A feasible point of a finite real matrix inequality system is extreme exactly when
`n` distinct constraints are tight there and their rows are linearly independent, where
`n` is the number of columns. -/
theorem mem_extremePoints_iff_exists_independent_active_rows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {xbar : Fin n → ℝ}
    (hxbar : xbar ∈ primal_feasible_region A b) :
    xbar ∈ (primal_feasible_region A b).extremePoints ℝ ↔
      ∃ I : Fin n ↪ Fin m,
        (∀ i : Fin n, (A *ᵥ xbar) (I i) = b (I i)) ∧
          LinearIndependent ℝ (fun i : Fin n ↦ A (I i)) := by
  constructor
  · exact exists_independent_active_rows_of_extremePoint A b hxbar
  · rintro ⟨I, hactive, hlin⟩
    refine (mem_extremePoints_iff_left).2 ?_
    refine ⟨hxbar, ?_⟩
    intro x hx y hy hseg
    obtain ⟨α, β, hα_pos, hβ_pos, hαβ, hcomb⟩ := hseg
    have hx_active_rows : ∀ i : Fin n, (A *ᵥ x) (I i) = b (I i) := by
      intro i
      have hweighted := congrArg (fun z : Fin n → ℝ ↦ (A *ᵥ z) (I i)) hcomb
      have hweighted' :
          α * (A *ᵥ x) (I i) + β * (A *ᵥ y) (I i) = b (I i) := by
        simpa [hactive i, Matrix.mulVec_add, Matrix.mulVec_smul] using hweighted
      -- Feasibility and positivity force equality on every selected active row.
      by_cases hstrict : (A *ᵥ x) (I i) < b (I i)
      · have hx_lt : α * (A *ᵥ x) (I i) < α * b (I i) := by
          exact mul_lt_mul_of_pos_left hstrict hα_pos
        have hy_le : β * (A *ᵥ y) (I i) ≤ β * b (I i) := by
          exact mul_le_mul_of_nonneg_left (hy (I i)) hβ_pos.le
        have hsum_eq : α * b (I i) + β * b (I i) = b (I i) := by
          calc
            α * b (I i) + β * b (I i) = (α + β) * b (I i) := by ring
            _ = b (I i) := by rw [hαβ, one_mul]
        have hlt :
            α * (A *ᵥ x) (I i) + β * (A *ᵥ y) (I i) < b (I i) := by
          calc
            α * (A *ᵥ x) (I i) + β * (A *ᵥ y) (I i)
                < α * b (I i) + β * b (I i) := add_lt_add_of_lt_of_le hx_lt hy_le
            _ = b (I i) := hsum_eq
        linarith
      · exact le_antisymm (hx (I i)) (le_of_not_gt hstrict)
    have hdiff_zero : ∀ i : Fin n, A (I i) ⬝ᵥ (x - xbar) = 0 := by
      intro i
      have hrow :
          (A *ᵥ (x - xbar)) (I i) = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, hx_active_rows i, hactive i, sub_self]
      simpa [Matrix.mulVec, dotProduct] using hrow
    -- The selected independent rows kill the displacement from `xbar`, so the segment endpoint
    -- must equal `xbar`.
    have hsub_zero : x - xbar = 0 :=
      eq_zero_of_independent_rows_annihilate hlin hdiff_zero
    exact sub_eq_zero.mp hsub_zero

/-- The coordinate slice turns an extreme recession ray into an extreme
point because every slice segment through `r` stays on the singleton ray. -/
lemma extremePoint_coneCoordinateSlice
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfPolyhedron (primal_feasible_region A b) r)
    (j : Fin n)
    (hrj : r j ≠ 0) :
    r ∈ (primal_feasible_region (coneCoordinateSliceMatrix A j) (coneCoordinateSliceRhs r j)).extremePoints
      ℝ := by
  have hr_edge :
      IsEdgeOf (recessionCone ℝ (primal_feasible_region A b))
        (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    exact (isExtremeRayOfCone_iff).1 ((isExtremeRayOfPolyhedron_iff).1 hr)
  refine (mem_extremePoints_iff_left).2 ?_
  constructor
  · exact extremeRay_mem_coneCoordinateSlice A b hP_nonempty hr j
  · intro x hx y hy hr_open
    have hx_recession : x ∈ recessionCone ℝ (primal_feasible_region A b) := by
      rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
      exact (mem_coneCoordinateSlice_iff A r j).mp hx |>.1
    have hy_recession : y ∈ recessionCone ℝ (primal_feasible_region A b) := by
      rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
      exact (mem_coneCoordinateSlice_iff A r j).mp hy |>.1
    have hx_ray :
        x ∈ (PointedCone.hull ℝ ({r} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      hr_edge.isExtreme.left_mem_of_mem_openSegment
        hx_recession hy_recession (Conic.ray_self_mem (R := ℝ) r) hr_open
    exact eq_of_mem_coneCoordinateSlice_and_mem_singletonRayHull A j hrj hx hx_ray

/-- Deleting the unique auxiliary slice row leaves `n - 1` original
rows that annihilate `r` and remain linearly independent. -/
lemma exists_independent_rows_of_coordinateSlice
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    {r : Fin n → ℝ}
    (j : Fin n)
    (hrj : r j ≠ 0)
    (J : Fin n ↪ Fin (m + 2))
    (hJ_active :
      ∀ i : Fin n,
        (coneCoordinateSliceMatrix A j *ᵥ r) (J i) = coneCoordinateSliceRhs r j (J i))
    (hJ_linearIndependent :
      LinearIndependent ℝ (fun i : Fin n ↦ coneCoordinateSliceMatrix A j (J i))) :
    ∃ I : Fin (n - 1) ↪ Fin m,
      (∀ i : Fin (n - 1), (A *ᵥ r) (I i) = 0) ∧
        LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) := by
  have haux_exists : ∃ kAux : Fin n, J kAux = 0 ∨ J kAux = 1 := by
    by_contra haux
    have hJ_nonaux : ∀ k : Fin n, J k ≠ 0 ∧ J k ≠ 1 := by
      intro k
      constructor
      · intro h0
        exact haux ⟨k, Or.inl h0⟩
      · intro h1
        exact haux ⟨k, Or.inr h1⟩
    let tail : Fin n → Fin m := fun k ↦
      Classical.choose
        (exists_tail_index_of_ne_auxiliary_slice_row (hJ_nonaux k).1 (hJ_nonaux k).2)
    have htail_eq : ∀ k : Fin n, J k = (tail k).succ.succ := by
      intro k
      exact
        Classical.choose_spec
          (exists_tail_index_of_ne_auxiliary_slice_row (hJ_nonaux k).1 (hJ_nonaux k).2)
    have htail_active : ∀ k : Fin n, (A *ᵥ r) (tail k) = 0 := by
      intro k
      have hk := hJ_active k
      rw [htail_eq k] at hk
      simpa [Matrix.mulVec, coneCoordinateSliceMatrix_tail_row, coneCoordinateSliceRhs_tail_row]
        using hk
    have htail_linearIndependent : LinearIndependent ℝ (fun k : Fin n ↦ A (tail k)) := by
      simpa [htail_eq, coneCoordinateSliceMatrix_tail_row] using hJ_linearIndependent
    have hr_zero : r = 0 := by
      apply eq_zero_of_independent_rows_annihilate htail_linearIndependent
      intro k
      simpa [Matrix.mulVec, dotProduct] using htail_active k
    exact hrj (by simpa [hr_zero])
  obtain ⟨kAux, hkAux⟩ := haux_exists
  have hno_two_aux :
      ∀ {a b : Fin n}, a ≠ b → J a = 0 → J b = 1 → False := by
    intro a b hab hJa hJb
    let e : Fin 2 → Fin n := ![a, b]
    have he_inj : Function.Injective e := by
      intro u v huv
      fin_cases u <;> fin_cases v
      · rfl
      · have : a = b := by simpa [e] using huv
        exact False.elim (hab this)
      · have : a = b := by simpa [e] using huv.symm
        exact False.elim (hab this)
      · rfl
    have hpair_linearIndependent :
        LinearIndependent ℝ
          (fun t : Fin 2 ↦ coneCoordinateSliceMatrix A j (J (e t))) :=
      hJ_linearIndependent.comp e he_inj
    let pairRows : Fin 2 → Fin n → ℝ :=
      ![coneCoordinateSliceMatrix A j 0, coneCoordinateSliceMatrix A j 1]
    have hpair_eq :
        (fun t : Fin 2 ↦ coneCoordinateSliceMatrix A j (J (e t))) = pairRows := by
      funext t
      fin_cases t <;> simp [pairRows, e, hJa, hJb]
    have hpair_linearIndependent' :
        LinearIndependent ℝ (fun t : Fin 2 ↦ pairRows t) := by
      simpa [hpair_eq] using hpair_linearIndependent
    exact not_linearIndependent_auxiliary_slice_rows A j hpair_linearIndependent'
  have hother_nonaux :
      ∀ {k : Fin n}, k ≠ kAux → J k ≠ 0 ∧ J k ≠ 1 := by
    intro k hk
    constructor
    · intro hk0
      cases hkAux with
      | inl hkAux0 =>
          exact hk (J.injective (hk0.trans hkAux0.symm))
      | inr hkAux1 =>
          exact False.elim (hno_two_aux hk hk0 hkAux1)
    · intro hk1
      cases hkAux with
      | inl hkAux0 =>
          have hkAux_ne_k : kAux ≠ k := fun h => hk h.symm
          exact False.elim (hno_two_aux hkAux_ne_k hkAux0 hk1)
      | inr hkAux1 =>
          exact hk (J.injective (hk1.trans hkAux1.symm))
  have hn_cast : (n - 1) + 1 = n := by
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt kAux.is_lt))
  let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm kAux
  let skip : Fin (n - 1) → Fin n := fun i ↦ Fin.cast hn_cast (pivot.succAboveEmb i)
  have hskip_ne_aux : ∀ i : Fin (n - 1), skip i ≠ kAux := by
    intro i
    intro hskip
    have :
        pivot.succAboveEmb i = pivot := by
      apply Fin.cast_injective hn_cast
      simpa [skip, pivot] using hskip
    exact Fin.succAbove_ne pivot i this
  let tail : Fin (n - 1) → Fin m := fun i ↦
    Classical.choose
      (exists_tail_index_of_ne_auxiliary_slice_row
        ((hother_nonaux (k := skip i)) (hskip_ne_aux i)).1
        ((hother_nonaux (k := skip i)) (hskip_ne_aux i)).2)
  have htail_eq :
      ∀ i : Fin (n - 1), J (skip i) = (tail i).succ.succ := by
    intro i
    exact
      Classical.choose_spec
        (exists_tail_index_of_ne_auxiliary_slice_row
          ((hother_nonaux (k := skip i)) (hskip_ne_aux i)).1
          ((hother_nonaux (k := skip i)) (hskip_ne_aux i)).2)
  let I : Fin (n - 1) ↪ Fin m :=
    ⟨tail, by
      intro i i' hij
      apply pivot.succAboveEmb.inj'
      apply Fin.cast_injective hn_cast
      apply J.injective
      calc
        J (skip i) = (tail i).succ.succ := htail_eq i
        _ = (tail i').succ.succ := by simpa [hij]
        _ = J (skip i') := (htail_eq i').symm⟩
  refine ⟨I, ?_, ?_⟩
  · intro i
    have hi := hJ_active (skip i)
    rw [htail_eq i] at hi
    change (A *ᵥ r) (tail i) = 0
    simpa [Matrix.mulVec, coneCoordinateSliceMatrix_tail_row, coneCoordinateSliceRhs_tail_row]
      using hi
  · have hskip_linearIndependent :
        LinearIndependent ℝ
          (fun i : Fin (n - 1) ↦ coneCoordinateSliceMatrix A j (J (skip i))) := by
      exact hJ_linearIndependent.comp skip (by
        intro i i' hij
        apply pivot.succAboveEmb.inj'
        apply Fin.cast_injective hn_cast
        exact hij)
    change LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (tail i))
    simpa [htail_eq, coneCoordinateSliceMatrix_tail_row] using hskip_linearIndependent

section NormalizingSlice

variable {m n : ℕ}

/-- The pointwise sum of the rows of `A`. -/
@[expose] def rowSumFunctional (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ i : Fin m, A i j

/-- Pairing the row-sum functional with `x` is the sum of all row
evaluations `(A *ᵥ x) i`. -/
lemma rowSumFunctional_dotProduct_eq_sum_mulVec
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    rowSumFunctional A ⬝ᵥ x = ∑ i : Fin m, (A *ᵥ x) i := by
  have hrow : rowSumFunctional A = (1 : Fin m → ℝ) ᵥ* A := by
    funext j
    simp [rowSumFunctional, Matrix.vecMul, dotProduct]
  rw [hrow, ← Matrix.dotProduct_mulVec, one_dotProduct]

/-- The normalizing slice matrix adjoins the single row
`-rowSumFunctional A` to the original system `A *ᵥ x ≤ 0`. -/
@[expose] def normalizingSliceMatrix
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ :=
  fun i ↦ Fin.lastCases (-rowSumFunctional A) (fun i' ↦ A i') i

/-- The right-hand side for the normalizing slice is `0` on the original
rows and `1` on the added row. -/
@[expose] def normalizingSliceRhs : Fin (m + 1) → ℝ :=
  Fin.snoc (fun _ : Fin m ↦ (0 : ℝ)) 1

/-- Multiplying the normalizing slice matrix by `x` records the original
row evaluations `A *ᵥ x` together with the extra coordinate `-(rowSumFunctional A ⬝ᵥ x)`. -/
lemma normalizingSliceMatrix_mulVec
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    normalizingSliceMatrix A *ᵥ x =
      Fin.snoc (A *ᵥ x) (-(rowSumFunctional A ⬝ᵥ x)) := by
  -- Evaluate the augmented system row by row.
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [normalizingSliceMatrix, Matrix.mulVec, dotProduct, rowSumFunctional,
        Fin.sum_univ_castSucc, Fin.snoc_last, mul_comm, mul_left_comm, mul_assoc]
  | cast i =>
      simp [normalizingSliceMatrix, Matrix.mulVec, dotProduct, Fin.snoc_castSucc]

/-- Membership in the normalizing slice is equivalent to belonging to the
cone and satisfying the extra inequality `rowSumFunctional A ⬝ᵥ x ≥ -1`. -/
lemma mem_normalizingSlice_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ∈ primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs ↔
      x ∈ primal_feasible_region A 0 ∧ rowSumFunctional A ⬝ᵥ x ≥ -1 := by
  -- Split the augmented inequalities into the original homogeneous block and the final slice row.
  change normalizingSliceMatrix A *ᵥ x ≤ normalizingSliceRhs ↔
    x ∈ primal_feasible_region A 0 ∧ rowSumFunctional A ⬝ᵥ x ≥ -1
  rw [normalizingSliceMatrix_mulVec]
  constructor
  · intro hx
    refine ⟨(mem_primal_feasible_region_iff A 0 x).2 ?_, ?_⟩
    · intro i
      simpa [normalizingSliceRhs] using hx i.castSucc
    · have hlast := hx (Fin.last m)
      have hlast' : -(rowSumFunctional A ⬝ᵥ x) ≤ 1 := by
        simpa [normalizingSliceRhs] using hlast
      linarith
  · rintro ⟨hx, hslice⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa [normalizingSliceRhs] using neg_le.mpr hslice
    · simpa [normalizingSliceRhs] using (mem_primal_feasible_region_iff A 0 x).mp hx i

/-- On a pointed homogeneous cone, the row-sum functional is strictly
negative on every nonzero cone point. -/
lemma rowSumFunctional_neg_of_mem_of_ne_zero
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC_pointed : is_pointed ℝ (primal_feasible_region A 0))
    {x : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region A 0)
    (hx_ne_zero : x ≠ 0) :
    rowSumFunctional A ⬝ᵥ x < 0 := by
  -- First note that the row sum is never positive because each individual inequality is
  -- nonpositive on a cone point.
  have hx_nonpos : ∀ i : Fin m, (A *ᵥ x) i ≤ 0 := (mem_primal_feasible_region_iff A 0 x).mp hx
  have hsum_nonpos : rowSumFunctional A ⬝ᵥ x ≤ 0 := by
    rw [rowSumFunctional_dotProduct_eq_sum_mulVec]
    exact Finset.sum_nonpos fun i _ ↦ hx_nonpos i
  by_contra hnot_lt
  have hsum_zero : rowSumFunctional A ⬝ᵥ x = 0 :=
    le_antisymm hsum_nonpos (le_of_not_gt hnot_lt)
  have hAx_zero : A *ᵥ x = 0 := by
    -- If the sum of nonpositive row evaluations is zero, then every row evaluation vanishes.
    ext i
    have hzero_all :
        ∀ j : Fin m, (A *ᵥ x) j = 0 := by
      have hsum_eval : ∑ j : Fin m, (A *ᵥ x) j = 0 := by
        simpa [rowSumFunctional_dotProduct_eq_sum_mulVec A x] using hsum_zero
      intro j
      exact
        (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ hx_nonpos k).mp hsum_eval j (Finset.mem_univ j)
    exact hzero_all i
  have hx_lineality : x ∈ linealitySpace ℝ (primal_feasible_region A 0) :=
    (mem_linealitySpace_iff_mulVec_eq_zero (A := A) rfl).mpr hAx_zero
  -- Pointedness now forces the supposed nonzero cone point to vanish.
  exact hx_ne_zero ((is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hC_pointed) x hx_lineality)

/-- On the normalized slice `rowSumFunctional A ⬝ᵥ x = -1`, proper conic
decompositions of the cone ray generated by `x` are equivalent to open-segment decompositions of
`x` inside the slice polyhedron. -/
private lemma properConicCombination_iff_openSegment_on_normalizingSlice
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC_pointed : is_pointed ℝ (primal_feasible_region A 0))
    {x : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region A 0)
    (hx_norm : rowSumFunctional A ⬝ᵥ x = -1) :
    ProperConicCombinationOfDistinctConeRays (primal_feasible_region A 0) x ↔
      ∃ x' ∈ primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs,
        ∃ x'' ∈ primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs,
          x' ≠ x'' ∧ x ∈ openSegment ℝ x' x'' := by
  constructor
  · rintro ⟨r₁, r₂, hr₁, hr₂, hr₁_ne, hr₂_ne, hnot_sameRay, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
    let s₁ : ℝ := -(rowSumFunctional A ⬝ᵥ r₁)
    let s₂ : ℝ := -(rowSumFunctional A ⬝ᵥ r₂)
    let x₁ : Fin n → ℝ := s₁⁻¹ • r₁
    let x₂ : Fin n → ℝ := s₂⁻¹ • r₂
    have hs₁_pos : 0 < s₁ := by
      dsimp [s₁]
      linarith [rowSumFunctional_neg_of_mem_of_ne_zero
        A hC_pointed hr₁ hr₁_ne]
    have hs₂_pos : 0 < s₂ := by
      dsimp [s₂]
      linarith [rowSumFunctional_neg_of_mem_of_ne_zero
        A hC_pointed hr₂ hr₂_ne]
    have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁_pos
    have hs₂_ne : s₂ ≠ 0 := ne_of_gt hs₂_pos
    have hx₁_mem_cone : x₁ ∈ primal_feasible_region A 0 := by
      -- Normalize the first summand by the strictly positive row sum.
      exact
        matrix_polyhedral_cone_nonneg_smul_mem A hr₁
          (by positivity)
    have hx₂_mem_cone : x₂ ∈ primal_feasible_region A 0 := by
      -- Normalize the second summand by the strictly positive row sum.
      exact
        matrix_polyhedral_cone_nonneg_smul_mem A hr₂
          (by positivity)
    have hx₁_norm : rowSumFunctional A ⬝ᵥ x₁ = -1 := by
      -- The normalization is chosen precisely so that the slice equation becomes `-1`.
      calc
        rowSumFunctional A ⬝ᵥ x₁ = s₁⁻¹ * (rowSumFunctional A ⬝ᵥ r₁) := by
          simp [x₁, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        _ = s₁⁻¹ * (-s₁) := by simp [s₁]
        _ = -(s₁⁻¹ * s₁) := by ring
        _ = -1 := by simp [hs₁_ne]
    have hx₂_norm : rowSumFunctional A ⬝ᵥ x₂ = -1 := by
      -- The same normalization works for the second summand.
      calc
        rowSumFunctional A ⬝ᵥ x₂ = s₂⁻¹ * (rowSumFunctional A ⬝ᵥ r₂) := by
          simp [x₂, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        _ = s₂⁻¹ * (-s₂) := by simp [s₂]
        _ = -(s₂⁻¹ * s₂) := by ring
        _ = -1 := by simp [hs₂_ne]
    have hx₁_mem_slice : x₁ ∈ primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs := by
      -- Once the first summand is normalized, it lies on the slice boundary.
      exact (mem_normalizingSlice_iff A x₁).2 ⟨hx₁_mem_cone, by simpa [hx₁_norm]⟩
    have hx₂_mem_slice : x₂ ∈ primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs := by
      -- The same argument puts the second summand on the same boundary slice.
      exact (mem_normalizingSlice_iff A x₂).2 ⟨hx₂_mem_cone, by simpa [hx₂_norm]⟩
    have hr₁_scaled : r₁ = s₁ • x₁ := by
      dsimp [x₁]
      rw [smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul]
    have hr₂_scaled : r₂ = s₂ • x₂ := by
      dsimp [x₂]
      rw [smul_smul, mul_inv_cancel₀ hs₂_ne, one_smul]
    let a : ℝ := μ₁ * s₁
    let b : ℝ := μ₂ * s₂
    have ha_pos : 0 < a := by
      dsimp [a]
      positivity
    have hb_pos : 0 < b := by
      dsimp [b]
      positivity
    have hx_convex : x = a • x₁ + b • x₂ := by
      -- Rewrite the proper conic decomposition in terms of the normalized slice points.
      calc
        x = μ₁ • r₁ + μ₂ • r₂ := hdecomp
        _ = μ₁ • (s₁ • x₁) + μ₂ • (s₂ • x₂) := by rw [hr₁_scaled, hr₂_scaled]
        _ = a • x₁ + b • x₂ := by simp [a, b, smul_smul, mul_assoc]
    have hab : a + b = 1 := by
      -- Applying the row-sum functional to the convex decomposition forces the coefficients to
      -- add up to `1`.
      have hα := congrArg (fun z : Fin n → ℝ ↦ rowSumFunctional A ⬝ᵥ z) hx_convex
      have hα' :
          rowSumFunctional A ⬝ᵥ x =
            a * (rowSumFunctional A ⬝ᵥ x₁) + b * (rowSumFunctional A ⬝ᵥ x₂) := by
        simpa [dotProduct_add, dotProduct_smul, mul_comm, mul_left_comm, mul_assoc] using hα
      have hsum : rowSumFunctional A ⬝ᵥ x = -a - b := by
        calc
          rowSumFunctional A ⬝ᵥ x = a * (-1 : ℝ) + b * (-1 : ℝ) := by
            simpa [hx₁_norm, hx₂_norm] using hα'
          _ = -a - b := by ring
      linarith [hx_norm, hsum]
    have hx₁_ne_x₂ : x₁ ≠ x₂ := by
      intro hxeq
      have hsame₁ : SameRay ℝ r₁ x₁ := by
        rw [hr₁_scaled]
        exact SameRay.sameRay_pos_smul_left x₁ hs₁_pos
      have hsame₂ : SameRay ℝ x₁ r₂ := by
        rw [hxeq, hr₂_scaled]
        exact SameRay.sameRay_pos_smul_right x₂ hs₂_pos
      have hsame : SameRay ℝ r₁ r₂ := by
        refine SameRay.trans hsame₁ hsame₂ ?_
        intro hx₁_zero
        left
        rw [hr₁_scaled, hx₁_zero, smul_zero]
      exact hnot_sameRay hsame
    have hx_open : x ∈ openSegment ℝ x₁ x₂ := by
      -- The normalized conic decomposition is now an honest open-segment decomposition.
      refine (mem_openSegment_iff_div).2 ⟨a, b, ha_pos, hb_pos, ?_⟩
      simpa [hab] using hx_convex.symm
    exact ⟨x₁, hx₁_mem_slice, x₂, hx₂_mem_slice, hx₁_ne_x₂, hx_open⟩
  · rintro ⟨x', hx'_slice, x'', hx''_slice, hne, hseg⟩
    rcases (mem_openSegment_iff_div).mp hseg with ⟨a, b, ha, hb, hx_decomp⟩
    rcases (mem_normalizingSlice_iff A x').mp hx'_slice with ⟨hx'_cone, hx'_slice_ineq⟩
    rcases (mem_normalizingSlice_iff A x'').mp hx''_slice with ⟨hx''_cone, hx''_slice_ineq⟩
    let lam : ℝ := a / (a + b)
    let mu : ℝ := b / (a + b)
    have hlam_pos : 0 < lam := by
      dsimp [lam]
      positivity
    have hmu_pos : 0 < mu := by
      dsimp [mu]
      positivity
    have hlammu : lam + mu = 1 := by
      dsimp [lam, mu]
      have hab_ne : a + b ≠ 0 := by linarith
      field_simp [hab_ne]
    have hα_decomp := congrArg (fun z : Fin n → ℝ ↦ rowSumFunctional A ⬝ᵥ z) hx_decomp
    have hα_decomp' :
        lam * (rowSumFunctional A ⬝ᵥ x') + mu * (rowSumFunctional A ⬝ᵥ x'') = -1 := by
      simpa [lam, mu, hx_norm, dotProduct_add, dotProduct_smul, mul_comm, mul_left_comm, mul_assoc]
        using hα_decomp
    have hx'_norm : rowSumFunctional A ⬝ᵥ x' = -1 := by
      -- A convex combination of two slice points can hit the boundary `-1` only if both points
      -- already lie on that same boundary.
      have hx'_le : rowSumFunctional A ⬝ᵥ x' ≤ -1 := by
        by_contra hx'_gt
        have hx'_gt' : -1 < rowSumFunctional A ⬝ᵥ x' := lt_of_not_ge hx'_gt
        nlinarith [hα_decomp', hx''_slice_ineq, hx'_gt', hlam_pos, hmu_pos]
      linarith
    have hx''_norm : rowSumFunctional A ⬝ᵥ x'' = -1 := by
      -- The same argument applies symmetrically to the second endpoint.
      have hx''_le : rowSumFunctional A ⬝ᵥ x'' ≤ -1 := by
        by_contra hx''_gt
        have hx''_gt' : -1 < rowSumFunctional A ⬝ᵥ x'' := lt_of_not_ge hx''_gt
        nlinarith [hα_decomp', hx'_slice_ineq, hx''_gt', hlam_pos, hmu_pos]
      linarith
    have hx'_ne_zero : x' ≠ 0 := by
      intro hx'_zero
      simpa [hx'_zero] using hx'_norm
    have hx''_ne_zero : x'' ≠ 0 := by
      intro hx''_zero
      simpa [hx''_zero] using hx''_norm
    have hnot_sameRay : ¬ SameRay ℝ x' x'' := by
      intro hsame
      rcases SameRay.exists_pos hsame hx'_ne_zero hx''_ne_zero with ⟨u, v, hu, hv, huv⟩
      have hα_scaled := congrArg (fun z : Fin n → ℝ ↦ rowSumFunctional A ⬝ᵥ z) huv
      have huv_eq : u = v := by
        simpa [hx'_norm, hx''_norm, dotProduct_smul, mul_comm, mul_left_comm, mul_assoc]
          using hα_scaled
      have hscaled_eq : u • x' = u • x'' := by simpa [huv_eq] using huv
      have hsub_zero : x' - x'' = 0 := by
        have : u • (x' - x'') = 0 := by
          simpa [smul_sub] using sub_eq_zero.mpr hscaled_eq
        exact (smul_eq_zero.mp this).resolve_left (show u ≠ 0 from ne_of_gt hu)
      exact hne (sub_eq_zero.mp hsub_zero)
    exact ⟨x', x'', hx'_cone, hx''_cone, hx'_ne_zero, hx''_ne_zero, hnot_sameRay,
      lam, mu, hlam_pos, hmu_pos, hx_decomp.symm⟩

/-- Appending the always-active normalizing row converts `n - 1` active
independent original rows into `n` active independent rows of the augmented slice system. -/
private lemma exists_independent_active_rows_in_normalizingSlice
    (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ}
    (hx_norm : rowSumFunctional A ⬝ᵥ x = -1)
    (hrows :
      ∃ I : Fin (n - 1) ↪ Fin m,
        (∀ i : Fin (n - 1), (A *ᵥ x) (I i) = 0) ∧
          LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i))) :
    ∃ J : Fin n ↪ Fin (m + 1),
      (∀ j : Fin n, (normalizingSliceMatrix A *ᵥ x) (J j) = normalizingSliceRhs (J j)) ∧
        LinearIndependent ℝ (fun j : Fin n ↦ normalizingSliceMatrix A (J j)) := by
  rcases hrows with ⟨I, hactive, hlin⟩
  by_cases hn : n = 0
  · -- The slice equation `rowSumFunctional A ⬝ᵥ x = -1` rules out the degenerate zero-dimensional
    -- case, so this branch is contradictory.
    subst hn
    exfalso
    have hx_zero : x = 0 := by
      ext i
      exact Fin.elim0 i
    simpa [hx_zero] using hx_norm
  · have hn_cast : (n - 1) + 1 = n := by
      omega
    let rowsTail : Fin (n - 1) → Fin n → ℝ := fun i ↦ A (I i)
    have hrowsTail_ann :
        ∀ i : Fin (n - 1), rowsTail i ⬝ᵥ x = 0 := by
      intro i
      simpa [rowsTail, Matrix.mulVec, dotProduct] using hactive i
    have hspan_ann :
        ∀ v ∈ Submodule.span ℝ (Set.range rowsTail), v ⬝ᵥ x = 0 := by
      intro v hv
      -- Every row in the span of the chosen active rows still annihilates `x`.
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro y hy
        rcases hy with ⟨i, rfl⟩
        exact hrowsTail_ann i
      · simp
      · intro u w _ _ hu hw
        rw [add_dotProduct, hu, hw]
        simp
      · intro a v _ hv
        rw [smul_dotProduct, hv]
        simp
    have hnot_mem_span :
        -rowSumFunctional A ∉ Submodule.span ℝ (Set.range rowsTail) := by
      intro hmem
      have hzero := hspan_ann (-rowSumFunctional A) hmem
      have hone : (-rowSumFunctional A) ⬝ᵥ x = 1 := by
        have hneg :
            (-rowSumFunctional A) ⬝ᵥ x = -(rowSumFunctional A ⬝ᵥ x) := by
          simp [dotProduct, Finset.sum_neg_distrib]
        linarith [hx_norm, hneg]
      linarith
    have hrows_head :
        LinearIndependent ℝ (Fin.cons (-rowSumFunctional A) rowsTail :
          Fin ((n - 1) + 1) → Fin n → ℝ) := by
      -- The added normalizing row is independent from the rows that already vanish on `x`.
      exact hlin.finCons hnot_mem_span
    let e : Fin n ≃ Fin ((n - 1) + 1) := (Fin.castOrderIso hn_cast.symm).toEquiv
    let J' : Fin ((n - 1) + 1) ↪ Fin (m + 1) :=
      ⟨Fin.cons (Fin.last m) (fun i : Fin (n - 1) ↦ (I i).castSucc),
        (Fin.cons_injective_iff).2 ⟨by
          rintro ⟨i, hi⟩
          exact Fin.castSucc_ne_last (I i) hi,
        fun i i' hij ↦ I.injective (Fin.castSucc_injective _ hij)⟩⟩
    let J : Fin n ↪ Fin (m + 1) :=
      ⟨fun i ↦ J' (e i), fun i i' hij ↦ e.injective (J'.injective hij)⟩
    have hJ'_active :
        ∀ i : Fin ((n - 1) + 1),
          (normalizingSliceMatrix A *ᵥ x) (J' i) = normalizingSliceRhs (J' i) := by
      intro i
      cases i using Fin.cases with
      | zero =>
          -- The prepended row is the always-active normalizing equation.
          simpa [J', normalizingSliceMatrix_mulVec, normalizingSliceRhs, hx_norm]
      | succ i =>
          -- The tail rows are exactly the original active homogeneous rows.
          simpa [J', normalizingSliceMatrix_mulVec, normalizingSliceRhs] using hactive i
    have hJ'_linearIndependent :
        LinearIndependent ℝ (fun i : Fin ((n - 1) + 1) ↦ normalizingSliceMatrix A (J' i)) := by
      -- Reindex the prepended row family through the explicit embedding `J'`.
      have hrows_eq :
          (fun i : Fin ((n - 1) + 1) ↦ normalizingSliceMatrix A (J' i)) =
            Fin.cons (-rowSumFunctional A) rowsTail := by
        funext i
        cases i using Fin.cases with
        | zero =>
            simp [J', normalizingSliceMatrix]
        | succ i =>
            simp [J', rowsTail, normalizingSliceMatrix]
      simpa [hrows_eq] using hrows_head
    have hJ_linearIndependent :
        LinearIndependent ℝ (fun i : Fin n ↦ normalizingSliceMatrix A (J i)) := by
      exact hJ'_linearIndependent.comp e e.injective
    refine ⟨J, ?_, hJ_linearIndependent⟩
    intro i
    -- Transport the active equalities from the `(n - 1) + 1` indexing to `Fin n`.
    simpa [J, e] using hJ'_active (e i)

/-- Any active independent `n`-tuple of augmented slice rows must use
the added normalizing row, and deleting it yields `n - 1` active independent original rows. -/
private lemma exists_independent_active_rows_of_normalizingSlice
    (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region A 0)
    (hx_ne_zero : x ≠ 0)
    (hx_norm : rowSumFunctional A ⬝ᵥ x = -1)
    (hrows :
      ∃ J : Fin n ↪ Fin (m + 1),
        (∀ j : Fin n, (normalizingSliceMatrix A *ᵥ x) (J j) = normalizingSliceRhs (J j)) ∧
          LinearIndependent ℝ (fun j : Fin n ↦ normalizingSliceMatrix A (J j))) :
    ∃ I : Fin (n - 1) ↪ Fin m,
      (∀ i : Fin (n - 1), (A *ᵥ x) (I i) = 0) ∧
        LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) := by
  rcases hrows with ⟨J, hJ_active, hJ_linearIndependent⟩
  by_cases hn : n = 0
  · -- A nonzero vector cannot live in the zero-dimensional ambient space.
    subst hn
    exfalso
    apply hx_ne_zero
    ext i
    exact Fin.elim0 i
  · have haux_present : ∃ k : Fin n, J k = Fin.last m := by
      by_contra haux_absent
      have hJ_notlast : ∀ k : Fin n, J k ≠ Fin.last m := by
        intro k hk
        exact haux_absent ⟨k, hk⟩
      let tail : Fin n → Fin m := fun k ↦ Fin.castPred (J k) (hJ_notlast k)
      have htail_row :
          ∀ k : Fin n, normalizingSliceMatrix A (J k) = A (tail k) := by
        intro k
        -- If the auxiliary row never appears, every chosen augmented row is really an original row.
        have hcast : (tail k).castSucc = J k :=
          Fin.castSucc_castPred (J k) (hJ_notlast k)
        rw [← hcast]
        simp [normalizingSliceMatrix]
      have htail_linearIndependent :
          LinearIndependent ℝ (fun k : Fin n ↦ A (tail k)) := by
        simpa [htail_row] using hJ_linearIndependent
      have htail_ann :
          ∀ k : Fin n, A (tail k) ⬝ᵥ x = 0 := by
        intro k
        have hk_active := hJ_active k
        rw [show J k = (tail k).castSucc by
          exact Fin.castSucc_castPred (J k) (hJ_notlast k)] at hk_active
        have hk_row : (A *ᵥ x) (tail k) = 0 := by
          simpa [normalizingSliceMatrix_mulVec, normalizingSliceRhs] using hk_active
        simpa [Matrix.mulVec, dotProduct] using hk_row
      -- Without the auxiliary row, all `n` chosen original rows annihilate `x`, forcing `x = 0`.
      exact hx_ne_zero (eq_zero_of_independent_rows_annihilate htail_linearIndependent htail_ann)
    obtain ⟨kAux, hkAux⟩ := haux_present
    have hn_cast : (n - 1) + 1 = n := by
      omega
    let pivot : Fin ((n - 1) + 1) := Fin.cast hn_cast.symm kAux
    let skip : Fin (n - 1) → Fin n := fun i ↦ Fin.cast hn_cast (pivot.succAboveEmb i)
    have hskip_ne_aux : ∀ i : Fin (n - 1), skip i ≠ kAux := by
      intro i
      intro hskip
      have :
          pivot.succAboveEmb i = pivot := by
        apply Fin.cast_injective hn_cast
        simpa [skip, pivot] using hskip
      exact Fin.succAbove_ne pivot i this
    have hskip_notlast : ∀ i : Fin (n - 1), J (skip i) ≠ Fin.last m := by
      intro i hij
      exact hskip_ne_aux i (J.injective (hij.trans hkAux.symm))
    let tail : Fin (n - 1) → Fin m := fun i ↦ Fin.castPred (J (skip i)) (hskip_notlast i)
    have htail_eq :
        ∀ i : Fin (n - 1), J (skip i) = (tail i).castSucc := by
      intro i
      exact (Fin.castSucc_castPred (J (skip i)) (hskip_notlast i)).symm
    let I : Fin (n - 1) ↪ Fin m :=
      ⟨tail, by
        intro i i' hij
        apply pivot.succAboveEmb.inj'
        apply Fin.cast_injective hn_cast
        apply J.injective
        calc
          J (skip i) = (tail i).castSucc := htail_eq i
          _ = (tail i').castSucc := by simpa [hij]
          _ = J (skip i') := (htail_eq i').symm⟩
    refine ⟨I, ?_, ?_⟩
    · intro i
      -- After deleting the auxiliary row, the remaining active slice equalities are exactly the
      -- original homogeneous active equalities.
      have hi := hJ_active (skip i)
      rw [htail_eq i] at hi
      have hi' : (A *ᵥ x) (tail i) = 0 := by
        simpa [normalizingSliceMatrix_mulVec, normalizingSliceRhs] using hi
      change (A *ᵥ x) (tail i) = 0
      exact hi'
    · have hskip_linearIndependent :
          LinearIndependent ℝ
            (fun i : Fin (n - 1) ↦ normalizingSliceMatrix A (J (skip i))) := by
        exact hJ_linearIndependent.comp skip (by
          intro i i' hij
          apply pivot.succAboveEmb.inj'
          apply Fin.cast_injective hn_cast
          exact hij)
      -- Deleting the unique auxiliary row leaves the original active row family.
      change LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (tail i))
      simpa [htail_eq, normalizingSliceMatrix] using hskip_linearIndependent

/-- In a homogeneous real matrix cone with zero lineality, a nonzero feasible vector
generates an extreme ray exactly when `n - 1` distinct tight inequalities have linearly
independent rows, where `n` is the number of columns. -/
theorem isExtremeRay_iff_exists_independent_active_rows
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hC_pointed : is_pointed ℝ (primal_feasible_region A 0))
    {rbar : Fin n → ℝ}
    (hrbar : rbar ∈ primal_feasible_region A 0)
    (hrbar_ne_zero : rbar ≠ 0) :
    IsExtremeRayOfCone (primal_feasible_region A 0) rbar ↔
      ∃ I : Fin (n - 1) ↪ Fin m,
        (∀ i : Fin (n - 1), (A *ᵥ rbar) (I i) = 0) ∧
          LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) := by
  let α : Fin n → ℝ := rowSumFunctional A
  let scale : ℝ := -(α ⬝ᵥ rbar)
  let c : ℝ := scale⁻¹
  let rhat : Fin n → ℝ := c • rbar
  have hcone :
      ∃ K : PointedCone ℝ (Fin n → ℝ), (K : Set (Fin n → ℝ)) = primal_feasible_region A 0 := by
    -- The homogeneous system already carries the canonical cone structure needed by the
    -- cone/extreme-ray criterion.
    exact ⟨matrix_polyhedral_cone_pointedCone A, rfl⟩
  have hα_neg : α ⬝ᵥ rbar < 0 := by
    -- The row-sum functional is strictly negative on every nonzero cone point.
    simpa [α] using
      rowSumFunctional_neg_of_mem_of_ne_zero
        A hC_pointed hrbar hrbar_ne_zero
  have hscale_pos : 0 < scale := by
    dsimp [scale]
    linarith
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hc_ne : c ≠ 0 := by
    exact ne_of_gt hc_pos
  have hrhat_mem : rhat ∈ primal_feasible_region A 0 := by
    -- Positive scaling keeps the generator on the same cone ray.
    exact matrix_polyhedral_cone_nonneg_smul_mem A hrbar hc_pos.le
  have hrhat_ne_zero : rhat ≠ 0 := by
    -- A positive rescaling of a nonzero generator remains nonzero.
    simpa [rhat] using smul_ne_zero hc_ne hrbar_ne_zero
  have hα_rhat : α ⬝ᵥ rhat = -1 := by
    -- The normalization places `rhat` exactly on the slice `α ⬝ᵥ x = -1`.
    calc
      α ⬝ᵥ rhat = c * (α ⬝ᵥ rbar) := by
        simp [rhat, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ = c * (-scale) := by simp [scale]
      _ = -(c * scale) := by ring
      _ = -1 := by
        dsimp [c]
        simp [ne_of_gt hscale_pos]
  have hrhat_sameRay : SameRay ℝ rbar rhat := by
    -- Positive rescaling does not change the generated ray.
    simpa [rhat] using (SameRay.sameRay_pos_smul_right (R := ℝ) rbar hc_pos)
  have hrhat_mem_slice :
      rhat ∈ primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs := by
    -- The normalized vector still satisfies the original cone inequalities and now lies on the
    -- slice boundary.
    exact (mem_normalizingSlice_iff A rhat).2 ⟨hrhat_mem, by simpa [α, hα_rhat]⟩
  have hrhat_extreme_iff_extremePoint :
      IsExtremeRayOfCone (primal_feasible_region A 0) rhat ↔
        rhat ∈
          (primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs).extremePoints ℝ := by
    -- The cone-side "no proper conic combination" criterion matches the slice-side
    -- "no open-segment decomposition" criterion exactly on `α ⬝ᵥ x = -1`.
    rw [isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      hcone hrhat_mem hrhat_ne_zero]
    rw [Set.mem_extremePoints_iff_no_openSegment hrhat_mem_slice]
    constructor
    · intro hno hseg
      exact hno
        ((properConicCombination_iff_openSegment_on_normalizingSlice
          A hC_pointed hrhat_mem (by simpa [α] using hα_rhat)).mpr hseg)
    · intro hno hproper
      exact hno
        ((properConicCombination_iff_openSegment_on_normalizingSlice
          A hC_pointed hrhat_mem (by simpa [α] using hα_rhat)).mp hproper)
  have hrhat_extremePoint_iff_active :
      rhat ∈ (primal_feasible_region (normalizingSliceMatrix A) normalizingSliceRhs).extremePoints ℝ ↔
        ∃ I : Fin (n - 1) ↪ Fin m,
          (∀ i : Fin (n - 1), (A *ᵥ rhat) (I i) = 0) ∧
            LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) := by
    constructor
    · intro hrhat_extremePoint
      obtain ⟨J, hJ_active, hJ_linearIndependent⟩ :=
        (mem_extremePoints_iff_exists_independent_active_rows
          (normalizingSliceMatrix A) normalizingSliceRhs hrhat_mem_slice).mp hrhat_extremePoint
      -- Strip the added normalizing row back off the slice witness.
      exact
        exists_independent_active_rows_of_normalizingSlice
          A hrhat_mem hrhat_ne_zero (by simpa [α] using hα_rhat)
          ⟨J, hJ_active, hJ_linearIndependent⟩
    · intro hrows
      have haugmented :
          ∃ J : Fin n ↪ Fin (m + 1),
            (∀ j : Fin n,
              (normalizingSliceMatrix A *ᵥ rhat) (J j) = normalizingSliceRhs (J j)) ∧
              LinearIndependent ℝ (fun j : Fin n ↦ normalizingSliceMatrix A (J j)) :=
        exists_independent_active_rows_in_normalizingSlice
          A (by simpa [α] using hα_rhat) hrows
      -- The vertex criterion converts the augmented active-row witness into a vertex witness.
      exact
        (mem_extremePoints_iff_exists_independent_active_rows
          (normalizingSliceMatrix A) normalizingSliceRhs hrhat_mem_slice).mpr haugmented
  have hrhat_extreme_iff_active :
      IsExtremeRayOfCone (primal_feasible_region A 0) rhat ↔
        ∃ I : Fin (n - 1) ↪ Fin m,
          (∀ i : Fin (n - 1), (A *ᵥ rhat) (I i) = 0) ∧
            LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) := by
    exact hrhat_extreme_iff_extremePoint.trans hrhat_extremePoint_iff_active
  have hactive_scale :
      (∃ I : Fin (n - 1) ↪ Fin m,
        (∀ i : Fin (n - 1), (A *ᵥ rbar) (I i) = 0) ∧
          LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i))) ↔
      (∃ I : Fin (n - 1) ↪ Fin m,
        (∀ i : Fin (n - 1), (A *ᵥ rhat) (I i) = 0) ∧
          LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i))) := by
    constructor
    · rintro ⟨I, hI_active, hI_linearIndependent⟩
      refine ⟨I, ?_, hI_linearIndependent⟩
      intro i
      -- Positive scaling preserves the active-equality condition.
      simp [rhat, Matrix.mulVec_smul, hI_active i, mul_comm]
    · rintro ⟨I, hI_active, hI_linearIndependent⟩
      refine ⟨I, ?_, hI_linearIndependent⟩
      intro i
      have hi : c * (A *ᵥ rbar) (I i) = 0 := by
        simpa [rhat, Matrix.mulVec_smul, mul_comm] using hI_active i
      exact (mul_eq_zero.mp hi).resolve_left hc_ne
  constructor
  · intro hrbar_extreme
    have hrhat_extreme :
        IsExtremeRayOfCone (primal_feasible_region A 0) rhat := by
      -- Normalize the generator and stay on the same extreme ray.
      exact isExtremeRayOfCone_of_sameRay hrbar_extreme hrhat_sameRay hrhat_ne_zero
    exact hactive_scale.mpr (hrhat_extreme_iff_active.mp hrhat_extreme)
  · intro hrows
    have hrhat_rows :
        ∃ I : Fin (n - 1) ↪ Fin m,
          (∀ i : Fin (n - 1), (A *ᵥ rhat) (I i) = 0) ∧
            LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) :=
      hactive_scale.mp hrows
    have hrhat_extreme :
        IsExtremeRayOfCone (primal_feasible_region A 0) rhat :=
      hrhat_extreme_iff_active.mpr hrhat_rows
    -- Transport extremality back along the positive same-ray normalization.
    exact isExtremeRayOfCone_of_sameRay hrhat_extreme hrhat_sameRay.symm hrbar_ne_zero

/-- A nonzero feasible vector of a homogeneous matrix system generates an extreme ray exactly
when it admits no proper conic combination of two distinct feasible rays. The cone may have
nonzero lineality. -/
theorem isExtremeRay_iff_no_proper_conic_combination
    (A : Matrix (Fin m) (Fin n) ℝ)
    {rbar : Fin n → ℝ}
    (hrbar : rbar ∈ primal_feasible_region A 0)
    (hrbar_ne_zero : rbar ≠ 0) :
    IsExtremeRayOfCone (primal_feasible_region A 0) rbar ↔
      ¬ ProperConicCombinationOfDistinctConeRays (primal_feasible_region A 0) rbar := by
  exact
    isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨matrix_polyhedral_cone_pointedCone A, rfl⟩ hrbar hrbar_ne_zero

end NormalizingSlice

/-- An extreme recession ray of a nonempty pointed matrix polyhedron annihilates
`n - 1` linearly independent rows of its defining matrix. -/
lemma exists_independent_active_rows_of_extremeRecessionRay
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (hP_pointed : is_pointed ℝ (primal_feasible_region A b))
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfPolyhedron (primal_feasible_region A b) r) :
    ∃ I : Fin (n - 1) ↪ Fin m,
      (∀ i : Fin (n - 1), Matrix.mulVec A r (I i) = 0) ∧
        LinearIndependent ℝ (fun i : Fin (n - 1) ↦ A (I i)) := by
  have hr_ne_zero : r ≠ 0 := extremeRay_ne_zero ((isExtremeRayOfPolyhedron_iff).mp hr)
  have hrec : recessionCone ℝ (primal_feasible_region A b) = primal_feasible_region A 0 :=
    polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty
  have hC_pointed : is_pointed ℝ (primal_feasible_region A 0) :=
    hrec ▸ recessionCone_pointed_of_pointed hP_pointed
  have hr_cone : IsExtremeRayOfCone (primal_feasible_region A 0) r :=
    hrec ▸ isExtremeRayOfPolyhedron_iff.mp hr
  have hr_mem : r ∈ primal_feasible_region A 0 := hr_cone.mem
  exact (isExtremeRay_iff_exists_independent_active_rows A hC_pointed hr_mem hr_ne_zero).mp hr_cone

end Matrix
