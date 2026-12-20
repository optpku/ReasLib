/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Solution sets of linear equality constraints

Affine constraints over the reals define fibers of a matrix linear map, and
homogeneous constraints define its kernel. Two systems with the same row span
and a common feasible point have the same solution set. Every feasible system
therefore has an equivalent presentation with linearly independent rows and
at most as many equations as ambient coordinates.

For a system partitioned into basic and free coordinates, an invertible basic
block determines the basic coordinates from the free ones.
-/

@[expose] public section

noncomputable section

open Matrix

variable {ι κ : Type*} [Fintype κ]

/-- The affine feasible set cut out by the linear equations `B x = b`, viewed as the fiber of the
matrix linear map over `b`. -/
def affine_linear_constraint_set (B : Matrix ι κ ℝ) (b : ι → ℝ) : Set (κ → ℝ) :=
  B.mulVecLin ⁻¹' {b}

/-- Membership in `affine_linear_constraint_set B b` means satisfying the linear system
`B x = b`. -/
@[simp] theorem mem_affine_linear_constraint_set (B : Matrix ι κ ℝ) (b : ι → ℝ) (x : κ → ℝ) :
    x ∈ affine_linear_constraint_set B b ↔ B *ᵥ x = b := by
  simp [affine_linear_constraint_set]

/-- The homogeneous constraint set `ker B = {x | B x = 0}`, realized as the kernel of the matrix
linear map. -/
def homogeneous_linear_constraint_set (B : Matrix ι κ ℝ) : Set (κ → ℝ) :=
  LinearMap.ker B.mulVecLin

/-- Membership in `homogeneous_linear_constraint_set B` means solving the homogeneous system
`B x = 0`. -/
@[simp] theorem mem_homogeneous_linear_constraint_set (B : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ∈ homogeneous_linear_constraint_set B ↔ B *ᵥ x = 0 := by
  simp [homogeneous_linear_constraint_set]

namespace Matrix

/-- Every row-span vector annihilates a vector already annihilated by all
rows of `M`. -/
lemma dotProduct_eq_zero_of_mem_rowSpan
    {μ ν : Type*}
    [Fintype μ] [Fintype ν]
    (M : Matrix μ ν ℝ)
    {y : ν → ℝ}
    (hy : M *ᵥ y = 0) :
    ∀ v ∈ Submodule.span ℝ (Set.range M.row), v ⬝ᵥ y = 0 := by
  intro v hv
  -- Extend the vanishing dot-product relation from the matrix rows to their span.
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro w hw
    rcases hw with ⟨i, rfl⟩
    simpa [Matrix.mulVec, dotProduct] using congrFun hy i
  · simp
  · intro u w hu hw hu_zero hw_zero
    rw [add_dotProduct, hu_zero, hw_zero]
    simp
  · intro a w hw hw_zero
    rw [smul_dotProduct, hw_zero]
    simp

/-- If the row span of `N` lies in the row span of `M`, then every
kernel vector of `M.mulVecLin` is also a kernel vector of `N.mulVecLin`. -/
lemma mulVec_eq_zero_of_rowSpan_le
    {μ ρ ν : Type*}
    [Fintype μ] [Fintype ρ] [Fintype ν]
    (M : Matrix μ ν ℝ)
    (N : Matrix ρ ν ℝ)
    (hrows : Submodule.span ℝ (Set.range N.row) ≤ Submodule.span ℝ (Set.range M.row))
    {y : ν → ℝ}
    (hy : M *ᵥ y = 0) :
    N *ᵥ y = 0 := by
  ext i
  -- Each row of `N` lies in the row span of `M`, so it also annihilates `y`.
  have hi :
      N.row i ∈ Submodule.span ℝ (Set.range M.row) := by
    exact hrows (Submodule.subset_span (Set.mem_range_self i))
  simpa [Matrix.mulVec, dotProduct] using
    dotProduct_eq_zero_of_mem_rowSpan M hy (N.row i) hi

/-- Two affine equality systems with the same row span and the same base
point cut out the same solution set. -/
lemma equalitySolutionSet_eq_of_rowSpan_eq_and_feasiblePoint
    {μ ρ ν : Type*}
    [Fintype μ] [Fintype ρ] [Fintype ν]
    (M : Matrix μ ν ℝ)
    (d : μ → ℝ)
    (N : Matrix ρ ν ℝ)
    (e : ρ → ℝ)
    (y₀ : ν → ℝ)
    (hy₀M : M *ᵥ y₀ = d)
    (hy₀N : N *ᵥ y₀ = e)
    (hspan : Submodule.span ℝ (Set.range M.row) = Submodule.span ℝ (Set.range N.row)) :
    {y : ν → ℝ | M *ᵥ y = d} = {y : ν → ℝ | N *ᵥ y = e} := by
  ext y
  constructor
  · intro hy
    -- Translate to the homogeneous kernels and transport across the row-span equality.
    have hdiffM : M *ᵥ (y - y₀) = 0 := by
      rw [Matrix.mulVec_sub, hy, hy₀M, sub_self]
    have hdiffN : N *ᵥ (y - y₀) = 0 := by
      exact mulVec_eq_zero_of_rowSpan_le M N hspan.symm.le hdiffM
    have hsub : N *ᵥ y - N *ᵥ y₀ = 0 := by
      simpa [Matrix.mulVec_sub] using hdiffN
    calc
      N *ᵥ y = N *ᵥ y₀ := sub_eq_zero.mp hsub
      _ = e := hy₀N
  · intro hy
    -- The reverse direction uses the symmetric row-span transport.
    have hdiffN : N *ᵥ (y - y₀) = 0 := by
      rw [Matrix.mulVec_sub, hy, hy₀N, sub_self]
    have hdiffM : M *ᵥ (y - y₀) = 0 := by
      exact mulVec_eq_zero_of_rowSpan_le N M hspan.le hdiffN
    have hsub : M *ᵥ y - M *ᵥ y₀ = 0 := by
      simpa [Matrix.mulVec_sub] using hdiffM
    calc
      M *ᵥ y = M *ᵥ y₀ := sub_eq_zero.mp hsub
      _ = d := hy₀M

/-- A feasible affine equality system admits a row-basis presentation with at
most the ambient number of coordinates, and the retained rows are linearly independent. -/
lemma existsAffineEqualitySubsystem_le_ambient
    {μ ν : Type*}
    [Fintype μ] [Fintype ν]
    (M : Matrix μ ν ℝ)
    (d : μ → ℝ)
    (y₀ : ν → ℝ)
    (hy₀ : M *ᵥ y₀ = d) :
    ∃ r : ℕ,
      r ≤ Fintype.card ν ∧
        ∃ N : Matrix (Fin r) ν ℝ,
          ∃ e : Fin r → ℝ,
            LinearIndependent ℝ N.row ∧
              {y : ν → ℝ | M *ᵥ y = d} = {y : ν → ℝ | N *ᵥ y = e} := by
  let rowSpace : Submodule ℝ (ν → ℝ) := Submodule.span ℝ (Set.range M.row)
  let r : ℕ := Module.finrank ℝ rowSpace
  obtain ⟨rows, hrows_mem, hrows_span, hrows_linear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.row)
  let N : Matrix (Fin r) ν ℝ := fun i j ↦ rows i j
  let e : Fin r → ℝ := N *ᵥ y₀
  have hr_le : r ≤ Fintype.card ν := by
    -- The row space lives inside the ambient `ν → ℝ`, so its finrank is bounded by `|ν|`.
    calc
      r = Module.finrank ℝ rowSpace := rfl
      _ ≤ Module.finrank ℝ (ν → ℝ) := Submodule.finrank_le rowSpace
      _ = Fintype.card ν := Module.finrank_fintype_fun_eq_card ℝ
  have hspan :
      Submodule.span ℝ (Set.range M.row) = Submodule.span ℝ (Set.range N.row) := by
    -- The selected rows span exactly the original row space.
    change Submodule.span ℝ (Set.range M.row) = Submodule.span ℝ (Set.range rows)
    exact hrows_span.symm
  have hy₀N : N *ᵥ y₀ = e := by
    rfl
  have _hlinear : LinearIndependent ℝ N.row := by
    -- The basis rows are linearly independent, so the compressed system has no redundant rows.
    change LinearIndependent ℝ rows
    exact hrows_linear
  refine ⟨r, hr_le, N, e, _hlinear, ?_⟩
  -- The same feasible base point transports equality of row spans to equality of affine systems.
  exact equalitySolutionSet_eq_of_rowSpan_eq_and_feasiblePoint M d N e y₀ hy₀ hy₀N hspan

/-- An invertible left block solves the basic coordinates of a
partitioned linear system `B u + C w = e`. -/
lemma fromCols_mulVec_eq_iff_of_isUnit
    {β γ : Type*}
    [Fintype β] [Fintype γ] [DecidableEq β]
    (B : Matrix β β ℝ)
    (C : Matrix β γ ℝ)
    (e : β → ℝ)
    (u : β → ℝ)
    (w : γ → ℝ)
    (hB : IsUnit B) :
    Matrix.fromCols B C *ᵥ Sum.elim u w = e ↔
      u = B⁻¹ *ᵥ (e - C *ᵥ w) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  constructor
  · intro hEq
    -- Move the free-coordinate contribution to the right-hand side before inverting `B`.
    have hBasic : B *ᵥ u = e - C *ᵥ w := by
      ext i
      have hi : (B *ᵥ u + C *ᵥ w) i = e i := by
        simpa [Matrix.fromCols_mulVec_sumElim] using congrFun hEq i
      have hi' := congrArg (fun t : ℝ => t - (C *ᵥ w) i) hi
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hi'
    -- Apply the inverse of `B` to solve explicitly for the basic coordinates.
    have hmul :
        B⁻¹ *ᵥ (B *ᵥ u) = B⁻¹ *ᵥ (e - C *ᵥ w) := by
      rw [hBasic]
    have hu : B⁻¹ *ᵥ (B *ᵥ u) = u := by
      calc
        B⁻¹ *ᵥ (B *ᵥ u) = (B⁻¹ * B) *ᵥ u :=
          Matrix.mulVec_mulVec u B⁻¹ B
        _ = u := by
              rw [Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec]
    simpa [hu] using hmul
  · intro hU
    -- Substitute the solved expression for `u` back into the block system.
    rw [Matrix.fromCols_mulVec_sumElim]
    calc
      B *ᵥ u + C *ᵥ w = B *ᵥ (B⁻¹ *ᵥ (e - C *ᵥ w)) + C *ᵥ w := by
            rw [hU]
      _ = e - C *ᵥ w + C *ᵥ w := by
            calc
              B *ᵥ (B⁻¹ *ᵥ (e - C *ᵥ w)) + C *ᵥ w
                  = (B * B⁻¹) *ᵥ (e - C *ᵥ w) + C *ᵥ w := by
                      simp [Matrix.mulVec_mulVec]
              _ = e - C *ᵥ w + C *ᵥ w := by
                    rw [Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
      _ = e := by
            ext i
            simp

/-- Multiplying a matrix whose columns are zero-extended from a subtype
by an ambient vector equals multiplying the original matrix by the restricted vector. -/
lemma mulVec_zeroExtend_subtype
    {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (p : β → Prop)
    [DecidablePred p]
    (D : Matrix α {b : β // p b} ℝ)
    (x : β → ℝ) :
    (fun i j ↦ if h : p j then D i ⟨j, h⟩ else 0 : Matrix α β ℝ) *ᵥ x =
      D *ᵥ (fun j : {b : β // p b} ↦ x j.1) := by
  -- Rewrite the subtype-indexed sum over the ambient owner with an indicator function.
  classical
  funext i
  simp only [Matrix.mulVec_apply_eq_sum]
  calc
    ∑ j, (if h : p j then D i ⟨j, h⟩ else 0) * x j
        = Finset.sum (Finset.univ.filter p)
            (fun j ↦ (if h : p j then D i ⟨j, h⟩ else 0) * x j) := by
              symm
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hp : p j <;> simp [hp]
    _ = ∑ j : {b : β // p b}, (if h : p j.1 then D i ⟨j.1, h⟩ else 0) * x j.1 := by
          simpa using
            (Finset.sum_subtype_eq_sum_filter
              (s := Finset.univ)
              (p := p)
              (f := fun j : β ↦ (if h : p j then D i ⟨j, h⟩ else 0) * x j)).symm
    _ = ∑ j : {b : β // p b}, D i j * x j.1 := by
          have hsubfun :
              (fun j : {b : β // p b} ↦
                (if h : p j.1 then D i ⟨j.1, h⟩ else 0) * x j.1) =
                fun j : {b : β // p b} ↦ D i j * x j.1 := by
            funext j
            have hj : p j.1 := j.2
            simp [hj]
          rw [hsubfun]

end Matrix
