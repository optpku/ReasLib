/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import ReasLib.Optimization.LinearProgramming.ImplicitEquality
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import ReasLib.LinearAlgebra.AffineSolutionSet
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.LinearAlgebra.Matrix.Rank

/-!
# Affine hull of a linear feasible region

The affine hull of a finite system of real linear inequalities is the solution
set obtained by imposing as equations the rows that are tight at every feasible
point. For a nonempty feasible region, the direction of the affine hull is the
kernel of the implicit-equality matrix, so its dimension is the ambient
dimension minus the rank of that matrix.
-/

open scoped Matrix

public section

namespace LinearProgramming

variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

/-- Every point in the affine hull of a finite real inequality system satisfies all
its implicit equalities. -/
theorem affineSpan_primal_subset_implicit_eq_set :
    (affineSpan ℝ (primal_feasible_region A b) : Set (Fin n → ℝ)) ⊆
      {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x = implicit_equality_rhs A b} := by
  intro x hx
  let Aeq := implicit_equality_matrix A b
  let beq := implicit_equality_rhs A b
  change Aeq *ᵥ x = beq
  refine affineSpan_induction (k := ℝ) (s := primal_feasible_region A b)
    (p := fun y : Fin n → ℝ ↦ Aeq *ᵥ y = beq) hx ?_ ?_
  · intro y hy
    rw [primal_feasible_region_eq_implicit_eq_and_remaining_subsystems A b] at hy
    exact hy.1
  · intro c u v w hu hv hw
    change Aeq *ᵥ (c • (u - v) + w) = beq
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hu, hv, hw,
      sub_self, smul_zero, zero_add]

/-- From a feasible point `xbar` that strictly satisfies every remaining inequality,
a positive step of length at most one toward any `xhat` satisfying the implicit
subsystem as inequalities stays feasible. -/
theorem exists_pos_step_mem_primal_of_implicit_le
    (xbar xhat : Fin n → ℝ)
    (hxbar : xbar ∈ primal_feasible_region A b)
    (hstrict : ∀ i ∈ remaining_inequality_indices A b, (A *ᵥ xbar) i < b i)
    (hxhat : implicit_equality_matrix A b *ᵥ xhat ≤ implicit_equality_rhs A b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ xbar + ε • (xhat - xbar) ∈ primal_feasible_region A b := by
  classical
  let slack (i : Fin m) : ℝ := b i - (A *ᵥ xbar) i
  let drift (i : Fin m) : ℝ := (A *ᵥ xhat) i - (A *ᵥ xbar) i
  let bound (i : Fin m) : ℝ := slack i / max 1 (drift i)
  let rows := Finset.univ.filter (fun i ↦ i ∈ remaining_inequality_indices A b)
  let bounds := insert 1 (rows.image bound)
  let ε := bounds.inf' (Finset.insert_nonempty _ _) id
  have hε_pos : 0 < ε := by
    apply (Finset.lt_inf'_iff _).2
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact zero_lt_one
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact div_pos (sub_pos.mpr (hstrict i (Finset.mem_filter.mp hi).2))
        (zero_lt_one.trans_le (le_max_left _ _))
  have hε_le_one : ε ≤ 1 :=
    Finset.inf'_le id (Finset.mem_insert_self 1 (rows.image bound))
  refine ⟨ε, hε_pos, hε_le_one, (mem_primal_feasible_region_iff A b _).2 ?_⟩
  intro i
  by_cases hi : i ∈ implicit_equality_indices A b
  · have hxbar_eq : (A *ᵥ xbar) i = b i :=
      (mem_implicit_equality_indices_iff A b i).1 hi
        ((mem_primal_feasible_region_iff A b xbar).1 hxbar)
    have hxhat_le : (A *ᵥ xhat) i ≤ b i := by
      simpa only [implicit_equality_mulVec_apply, implicit_equality_rhs_apply] using hxhat ⟨i, hi⟩
    have hslack := congrFun (primal_slack_lineMap A b xbar xhat ε) i
    have hnonneg :
        0 ≤ (1 - ε) * (b i - (A *ᵥ xbar) i) + ε * (b i - (A *ᵥ xhat) i) := by
      rw [hxbar_eq, sub_self, mul_zero, zero_add]
      exact mul_nonneg hε_pos.le (sub_nonneg.mpr hxhat_le)
    apply sub_nonneg.mp
    rw [← show AffineMap.lineMap xbar xhat ε = xbar + ε • (xhat - xbar) by
      rw [AffineMap.lineMap_apply_module', add_comm]]
    change 0 ≤ (b - A *ᵥ AffineMap.lineMap xbar xhat ε) i
    rw [hslack]
    exact hnonneg
  · have hi_mem : i ∈ remaining_inequality_indices A b := hi
    have hi_rows : i ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_mem⟩
    have hε_le_bound : ε ≤ bound i :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bound hi_rows))
    have hdenom : 0 < max 1 (drift i) := zero_lt_one.trans_le (le_max_left _ _)
    have hstep : ε * drift i ≤ slack i :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le).trans
        ((le_div_iff₀ hdenom).mp hε_le_bound)
    calc
      (A *ᵥ (xbar + ε • (xhat - xbar))) i = (A *ᵥ xbar) i + ε * drift i := by
        simp [drift, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
      _ ≤ (A *ᵥ xbar) i + slack i := by linarith [hstep]
      _ = b i := add_sub_cancel _ _

/-- If the feasible region is nonempty, every point satisfying the implicit subsystem
as inequalities lies in the affine hull of the feasible region. -/
theorem implicit_le_set_subset_affineSpan_primal
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x ≤ implicit_equality_rhs A b} ⊆
      (affineSpan ℝ (primal_feasible_region A b) : Set (Fin n → ℝ)) := by
  intro xhat hxhat
  obtain ⟨xbar, hxbar, hstrict⟩ :=
    exists_mem_polyhedron_le_set_strict_on_remaining_inequality_indices A b h_nonempty
  obtain ⟨ε, hε_pos, _, hxtilde⟩ :=
    exists_pos_step_mem_primal_of_implicit_le A b xbar xhat hxbar hstrict hxhat
  have hline :=
    AffineSubspace.mem_affineSpan_pair_of_nonzero_step xbar (xbar + ε • (xhat - xbar))
      xhat rfl hε_pos.ne'
  have hpair :
      ({xbar, xbar + ε • (xhat - xbar)} : Set (Fin n → ℝ)) ⊆ primal_feasible_region A b := by
    intro y hy
    rcases hy with rfl | rfl
    · exact hxbar
    · exact hxtilde
  exact affineSpan_mono ℝ hpair hline

private theorem implicit_subsystem_sets_eq_empty
    (hP : primal_feasible_region A b = ∅) :
    {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x = implicit_equality_rhs A b} = ∅ ∧
    {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x ≤ implicit_equality_rhs A b} = ∅ := by
  have hremaining := remaining_inequality_indices_eq_empty_of_polyhedron_le_set_eq_empty A b hP
  have hvacuous (x : Fin n → ℝ) :
      remaining_inequality_matrix A b *ᵥ x ≤ remaining_inequality_rhs A b := by
    intro i
    exact False.elim (by simpa only [hremaining, Set.mem_empty_iff_false] using i.2)
  constructor
  · rw [← hP, primal_feasible_region_eq_implicit_eq_and_remaining_subsystems A b]
    ext x
    exact ⟨fun hx ↦ ⟨hx, hvacuous x⟩, fun hx ↦ hx.1⟩
  · rw [← hP, primal_feasible_region_eq_implicit_and_remaining_subsystems A b]
    ext x
    exact ⟨fun hx ↦ ⟨hx, hvacuous x⟩, fun hx ↦ hx.1⟩

/-- The affine hull of a finite real inequality system is the solution set
of its implicit equalities. -/
theorem affineSpan_primal_eq_implicit_eq_set :
    (affineSpan ℝ (primal_feasible_region A b) : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x = implicit_equality_rhs A b} := by
  by_cases h_nonempty : Set.Nonempty (primal_feasible_region A b)
  · refine Set.Subset.antisymm (affineSpan_primal_subset_implicit_eq_set A b) ?_
    intro x hx
    exact implicit_le_set_subset_affineSpan_primal A b h_nonempty (le_of_eq hx)
  · have hP := Set.not_nonempty_iff_eq_empty.mp h_nonempty
    rw [hP, (implicit_subsystem_sets_eq_empty A b hP).1, AffineSubspace.span_empty]
    rfl

/-- The implicit subsystem of a finite real inequality system has the same solution
set whether its rows are imposed as equalities or as inequalities. -/
theorem implicit_eq_set_eq_implicit_le_set :
    {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x = implicit_equality_rhs A b} =
      {x : Fin n → ℝ | implicit_equality_matrix A b *ᵥ x ≤ implicit_equality_rhs A b} := by
  by_cases h_nonempty : Set.Nonempty (primal_feasible_region A b)
  · refine Set.Subset.antisymm (fun _ hx ↦ le_of_eq hx) ?_
    exact (implicit_le_set_subset_affineSpan_primal A b h_nonempty).trans
      (affineSpan_primal_subset_implicit_eq_set A b)
  · have hP := Set.not_nonempty_iff_eq_empty.mp h_nonempty
    obtain ⟨heq, hle⟩ := implicit_subsystem_sets_eq_empty A b hP
    rw [heq, hle]

/-- The direction of the affine hull of a nonempty primal feasible region is
the kernel of the matrix of its implicit equalities. -/
theorem direction_affineSpan_primal_eq_implicit_kernel
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    (affineSpan ℝ (primal_feasible_region A b)).direction =
      LinearMap.ker (implicit_equality_matrix A b).mulVecLin := by
  obtain ⟨x0, hx0⟩ := h_nonempty
  have hx0_eq := affineSpan_primal_subset_implicit_eq_set A b
    (subset_affineSpan ℝ (primal_feasible_region A b) hx0)
  have htranslate := matrix_solution_set_eq_point_translate_ker_of_mem
    (implicit_equality_matrix A b) (implicit_equality_rhs A b) hx0_eq
  have hspan : affineSpan ℝ (primal_feasible_region A b) =
      AffineSubspace.mk' x0 (implicit_equality_matrix A b).mulVecLin.ker :=
    SetLike.coe_injective ((affineSpan_primal_eq_implicit_eq_set A b).trans htranslate)
  rw [hspan, AffineSubspace.direction_mk']

/-- The affine dimension of a nonempty primal feasible region in `ℝⁿ` is `n` minus
the rank of its implicit-equality matrix. -/
theorem finrank_direction_affineSpan_primal_eq_sub_rank
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction =
      n - (implicit_equality_matrix A b).rank := by
  rw [direction_affineSpan_primal_eq_implicit_kernel A b h_nonempty]
  exact _root_.finrank_matrix_kernel_eq_ambient_sub_rank (implicit_equality_matrix A b)

end LinearProgramming
