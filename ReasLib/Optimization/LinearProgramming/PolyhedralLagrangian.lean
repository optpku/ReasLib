/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LagrangianRelaxation
public import ReasLib.Optimization.LinearProgramming.Duality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Lagrangian duality over a polyhedron

This module keeps one block of linear inequalities as a feasible region and
relaxes the other block with nonnegative multipliers. The partial Lagrangian
dual takes the infimum of the resulting extended-real maximization values.

If the stacked linear program or its dual is feasible, the partial
Lagrangian dual value equals the value with both blocks imposed. The module
also relates the dual value over a set to linear programming on its convex
hull when that hull has a suitable matrix presentation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 8.1.
-/

open scoped BigOperators Matrix

public section

namespace LinearProgramming

/-- The polyhedral partial Lagrangian dual value is the infimum in `EReal` of the relaxation
values over nonnegative multipliers for `A₁ x ≤ b₁`, retaining `C x ≤ d` as the base region. -/
@[expose] noncomputable def polyhedralLagrangianDualValue
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) : EReal :=
  LagrangianRelaxation.dualValue A₁ b₁ c (primal_feasible_region C d)

/-- `polyhedralLagrangianDualValue A₁ b₁ c C d` unfolds to the
infimum of the polyhedral Lagrangian-relaxation values over the nonnegative multipliers. -/
theorem polyhedralLagrangianDualValue_eq_sInf
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) :
    polyhedralLagrangianDualValue A₁ b₁ c C d =
      sInf
        ((fun lam : Fin m₁ → ℝ ↦
            lagrangian_relaxation_value A₁ b₁ c (primal_feasible_region C d) lam) ''
          Set.Ici (0 : Fin m₁ → ℝ)) :=
  rfl

/-- The penalized objective over `A₁ x ≤ b₁` splits into the dualized
objective for `c - λ A₁` plus the constant term `λ b₁`. -/
lemma penalizedObjective_eq_dualizedObjective
    {m₁ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (lam : Fin m₁ → ℝ)
    (x : Fin n → ℝ) :
    c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) =
      (c - lam ᵥ* A₁) ⬝ᵥ x + lam ⬝ᵥ b₁ := by
  calc
    c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x)
        = c ⬝ᵥ x + (lam ⬝ᵥ b₁ - lam ⬝ᵥ (A₁ *ᵥ x)) := by
            rw [dotProduct_sub]
    _ = c ⬝ᵥ x + (lam ⬝ᵥ b₁ - (lam ᵥ* A₁) ⬝ᵥ x) := by
          rw [Matrix.dotProduct_mulVec]
    _ = (c - lam ᵥ* A₁) ⬝ᵥ x + lam ⬝ᵥ b₁ := by
          rw [sub_dotProduct]
          ring

/-- Imposing both real inequality blocks is equivalent to imposing their stacked system. -/
private theorem feasibleSet_eq_stackedPrimalRegion
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) :
    let stackedA : Matrix (Fin (m₁ + p)) (Fin n) ℝ :=
      (Matrix.fromRows A₁ C).submatrix finSumFinEquiv.symm (Equiv.refl _)
    let stackedb : Fin (m₁ + p) → ℝ := Sum.elim b₁ d ∘ finSumFinEquiv.symm
    lagrangian_integer_feasible_set A₁ b₁ (primal_feasible_region C d) =
      primal_feasible_region stackedA stackedb := by
  intro stackedA stackedb
  ext x
  have hmul :=
    Matrix.submatrix_mulVec_equiv (Matrix.fromRows A₁ C) x finSumFinEquiv.symm (Equiv.refl _)
  rw [mem_lagrangian_integer_feasible_set_iff, mem_primal_feasible_region_iff C d x,
    mem_primal_feasible_region_iff]
  constructor
  · rintro ⟨hxC, hxA⟩ r
    rcases hsplit : finSumFinEquiv.symm r with i | j
    · have hr : r = finSumFinEquiv (Sum.inl i) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply r).symm
      rw [hr]
      have hEq :
          (stackedA *ᵥ x) (finSumFinEquiv (Sum.inl i)) =
            (Matrix.fromRows A₁ C *ᵥ x) (Sum.inl i) := by
        simpa [stackedA] using congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          stackedb (finSumFinEquiv (Sum.inl i)) = b₁ i := by
        simp [stackedb]
      rw [hEq, hRhs]
      simpa [Matrix.fromRows_mulVec] using hxA i
    · have hr : r = finSumFinEquiv (Sum.inr j) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply r).symm
      rw [hr]
      have hEq :
          (stackedA *ᵥ x) (finSumFinEquiv (Sum.inr j)) =
            (Matrix.fromRows A₁ C *ᵥ x) (Sum.inr j) := by
        simpa [stackedA] using congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          stackedb (finSumFinEquiv (Sum.inr j)) = d j := by
        simp [stackedb]
      rw [hEq, hRhs]
      simpa [Matrix.fromRows_mulVec] using hxC j
  · intro hx
    refine ⟨?_, ?_⟩
    · intro j
      have hrow := hx (finSumFinEquiv (Sum.inr j))
      have hEq :
          (stackedA *ᵥ x) (finSumFinEquiv (Sum.inr j)) =
            (Matrix.fromRows A₁ C *ᵥ x) (Sum.inr j) := by
        simpa [stackedA] using congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          stackedb (finSumFinEquiv (Sum.inr j)) = d j := by
        simp [stackedb]
      rw [hEq, hRhs] at hrow
      simpa [Matrix.fromRows_mulVec] using hrow
    · intro i
      have hrow := hx (finSumFinEquiv (Sum.inl i))
      have hEq :
          (stackedA *ᵥ x) (finSumFinEquiv (Sum.inl i)) =
            (Matrix.fromRows A₁ C *ᵥ x) (Sum.inl i) := by
        simpa [stackedA] using congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          stackedb (finSumFinEquiv (Sum.inl i)) = b₁ i := by
        simp [stackedb]
      rw [hEq, hRhs] at hrow
      simpa [Matrix.fromRows_mulVec] using hrow

/-- A feasible multiplier for the stacked system bounds the partial Lagrangian dual value
by its stacked dual objective. -/
private theorem polyhedralLagrangianDualValue_le_stackedDualObjective
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (u : Fin (m₁ + p) → ℝ) :
    let stackedA : Matrix (Fin (m₁ + p)) (Fin n) ℝ :=
      (Matrix.fromRows A₁ C).submatrix finSumFinEquiv.symm (Equiv.refl _)
    let stackedb : Fin (m₁ + p) → ℝ := Sum.elim b₁ d ∘ finSumFinEquiv.symm
    u ∈ dual_feasible_region stackedA c →
      polyhedralLagrangianDualValue A₁ b₁ c C d ≤ ((u ⬝ᵥ stackedb : ℝ) : EReal) := by
  intro stackedA stackedb hu
  let lam : Fin m₁ → ℝ := fun i ↦ u (Fin.castAdd p i)
  let mu : Fin p → ℝ := fun i ↦ u (Fin.natAdd m₁ i)
  have hlamNonneg : 0 ≤ lam := by
    intro i
    rcases (mem_dual_feasible_region_iff stackedA c u).mp hu with ⟨_, huNonneg⟩
    exact huNonneg (Fin.castAdd p i)
  have hmuNonneg : 0 ≤ mu := by
    intro i
    rcases (mem_dual_feasible_region_iff stackedA c u).mp hu with ⟨_, huNonneg⟩
    exact huNonneg (Fin.natAdd m₁ i)
  have hvecSplit :
      lam ᵥ* A₁ + mu ᵥ* C = c := by
    have hvec :=
      Matrix.submatrix_vecMul_equiv (Matrix.fromRows A₁ C) u finSumFinEquiv.symm (Equiv.refl _)
    have huSplit :
        (u ∘ finSumFinEquiv) ᵥ* Matrix.fromRows A₁ C = c := by
      rcases (mem_dual_feasible_region_iff stackedA c u).mp hu with ⟨huEq, _⟩
      ext j
      calc
        ((u ∘ finSumFinEquiv) ᵥ* Matrix.fromRows A₁ C) j = (u ᵥ* stackedA) j := by
            symm
            simpa [stackedA] using congrFun hvec j
        _ = c j := congrFun huEq j
    have hlamEq : ((u ∘ finSumFinEquiv) ∘ Sum.inl) = lam := by
      funext i
      rfl
    have hmuEq : ((u ∘ finSumFinEquiv) ∘ Sum.inr) = mu := by
      funext i
      rfl
    ext j
    simpa [Matrix.vecMul_fromRows, hlamEq, hmuEq] using congrFun huSplit j
  have hmuDual :
      mu ∈ dual_feasible_region C (c - lam ᵥ* A₁) := by
    rw [mem_dual_feasible_region_iff]
    refine ⟨?_, hmuNonneg⟩
    ext j
    have hj := congrFun hvecSplit j
    exact (eq_sub_iff_add_eq).2 <| by simpa [Pi.sub_apply, add_comm] using hj
  have hstackedObjective :
      u ⬝ᵥ stackedb = lam ⬝ᵥ b₁ + mu ⬝ᵥ d := by
    rw [dotProduct, dotProduct, dotProduct, Fin.sum_univ_add]
    simp [lam, mu, stackedb]
  have hRelaxLe :
      lagrangian_relaxation_value A₁ b₁ c (primal_feasible_region C d) lam ≤
        ((u ⬝ᵥ stackedb : ℝ) : EReal) := by
    rw [lagrangian_relaxation_value_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨x, hxPrimal, rfl⟩
    have hweak :
        (c - lam ᵥ* A₁) ⬝ᵥ x ≤ mu ⬝ᵥ d :=
      LinearProgramming.weak_duality_feasible_pair C d (c - lam ᵥ* A₁) hxPrimal hmuDual
    have hpenalized :
        c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) ≤ lam ⬝ᵥ b₁ + mu ⬝ᵥ d := by
      rw [penalizedObjective_eq_dualizedObjective A₁ b₁ c lam x]
      linarith
    have hpenalizedE :
        ((c ⬝ᵥ x + lam ⬝ᵥ (b₁ - A₁ *ᵥ x) : ℝ) : EReal) ≤
          ((lam ⬝ᵥ b₁ + mu ⬝ᵥ d : ℝ) : EReal) := by
      exact_mod_cast hpenalized
    simpa [hstackedObjective] using hpenalizedE
  have hLamInfs :
      polyhedralLagrangianDualValue A₁ b₁ c C d ≤
        lagrangian_relaxation_value A₁ b₁ c (primal_feasible_region C d) lam := by
    rw [polyhedralLagrangianDualValue_eq_sInf]
    exact sInf_le ⟨lam, hlamNonneg, rfl⟩
  exact hLamInfs.trans hRelaxLe

/-- When `convexHull ℝ Q` has a rational matrix presentation, the convexified feasible region
is the primal region of the stacked system. -/
theorem convexHullFeasibleSet_eq_stackedPrimalRegion
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (Q : Set (Fin n → ℝ))
    (C : Matrix (Fin p) (Fin n) ℚ)
    (d : Fin p → ℚ)
    (hconv :
      convexHull ℝ Q =
        rational_matrix_polyhedron C d) :
    let stackedA :
        Matrix (Fin (m₁ + p)) (Fin n) ℝ :=
      (Matrix.fromRows A₁ (C.map (Rat.castHom ℝ))).submatrix finSumFinEquiv.symm (Equiv.refl _)
    let stackedb : Fin (m₁ + p) → ℝ :=
      Sum.elim b₁ (fun i ↦ (d i : ℝ)) ∘ finSumFinEquiv.symm
    LagrangianRelaxation.convexHullFeasibleSet A₁ b₁ Q = primal_feasible_region stackedA stackedb := by
  change lagrangian_integer_feasible_set A₁ b₁ (convexHull ℝ Q) = _
  rw [hconv]
  exact feasibleSet_eq_stackedPrimalRegion A₁ b₁ _ _

/-- Every feasible dual certificate for the stacked rational hull presentation bounds the
Lagrangian dual value on the original base set by its stacked dual objective. -/
theorem dualValue_le_stackedDualObjective
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (Q : Set (Fin n → ℝ))
    (C : Matrix (Fin p) (Fin n) ℚ)
    (d : Fin p → ℚ)
    (hconv :
      convexHull ℝ Q =
        rational_matrix_polyhedron C d)
    (u : Fin (m₁ + p) → ℝ) :
    let stackedA :
        Matrix (Fin (m₁ + p)) (Fin n) ℝ :=
      (Matrix.fromRows A₁ (C.map (Rat.castHom ℝ))).submatrix finSumFinEquiv.symm (Equiv.refl _)
    let stackedb : Fin (m₁ + p) → ℝ :=
      Sum.elim b₁ (fun i ↦ (d i : ℝ)) ∘ finSumFinEquiv.symm
    u ∈ dual_feasible_region stackedA c →
      LagrangianRelaxation.dualValue A₁ b₁ c Q ≤ ((u ⬝ᵥ stackedb : ℝ) : EReal) := by
  intro stackedA stackedb hu
  have hDual :
      LagrangianRelaxation.dualValue A₁ b₁ c Q = polyhedralLagrangianDualValue A₁ b₁ c
        (C.map (Rat.castHom ℝ)) (fun i ↦ (d i : ℝ)) := by
    simp only [LagrangianRelaxation.dualValue_eq_sInf, polyhedralLagrangianDualValue_eq_sInf,
      LagrangianRelaxation.relaxationValue_eq_convexHull A₁ b₁ c Q, hconv]
  rw [hDual]
  exact polyhedralLagrangianDualValue_le_stackedDualObjective A₁ b₁ c _ _ u hu

/-- The partial Lagrangian dual value equals the extended-real primal value with both row blocks
imposed, provided the stacked primal feasible region or its LP dual feasible region is nonempty. -/
lemma polyhedralLagrangianDualValue_eq_integerProgramValue
    {m₁ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (c : Fin n → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (h_nonempty :
      Set.Nonempty (lagrangian_integer_feasible_set A₁ b₁ (primal_feasible_region C d)) ∨
        Set.Nonempty
          (dual_feasible_region
            ((Matrix.fromRows A₁ C).submatrix finSumFinEquiv.symm (Equiv.refl _))
            c)) :
    polyhedralLagrangianDualValue A₁ b₁ c C d =
      integer_program_value A₁ b₁ c (primal_feasible_region C d) := by
  let stackedA :
      Matrix (Fin (m₁ + p)) (Fin n) ℝ :=
    (Matrix.fromRows A₁ C).submatrix finSumFinEquiv.symm (Equiv.refl _)
  let stackedb : Fin (m₁ + p) → ℝ :=
    Sum.elim b₁ d ∘ finSumFinEquiv.symm
  have hRegion := feasibleSet_eq_stackedPrimalRegion A₁ b₁ C d
  have hWeak :
      integer_program_value A₁ b₁ c (primal_feasible_region C d) ≤
        polyhedralLagrangianDualValue A₁ b₁ c C d := by
    rw [integer_program_value_eq_sSup, polyhedralLagrangianDualValue_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact integer_program_value_le_lagrangian_relaxation_value A₁ b₁ c
      (primal_feasible_region C d) lam hlam
  have hDualUpper :
      polyhedralLagrangianDualValue A₁ b₁ c C d ≤
        sInf
          ((fun u : Fin (m₁ + p) → ℝ ↦ ((u ⬝ᵥ stackedb : ℝ) : EReal)) ''
            dual_feasible_region stackedA c) := by
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    exact polyhedralLagrangianDualValue_le_stackedDualObjective A₁ b₁ c C d u hu
  have hDuality :
      sSup
          ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
            primal_feasible_region stackedA stackedb) =
        sInf
          ((fun u : Fin (m₁ + p) → ℝ ↦ ((u ⬝ᵥ stackedb : ℝ) : EReal)) ''
            dual_feasible_region stackedA c) := by
    have hStackedNonempty :
        Set.Nonempty (primal_feasible_region stackedA stackedb) ∨
          Set.Nonempty (dual_feasible_region stackedA c) := by
      rcases h_nonempty with hprimal | hdual
      · left
        rw [← hRegion]
        exact hprimal
      · right
        simpa [stackedA] using hdual
    exact LinearProgramming.linear_program_duality_eq_except_both_empty stackedA stackedb c hStackedNonempty
  refine le_antisymm ?_ hWeak
  calc
    polyhedralLagrangianDualValue A₁ b₁ c C d ≤
        sInf
          ((fun u : Fin (m₁ + p) → ℝ ↦ ((u ⬝ᵥ stackedb : ℝ) : EReal)) ''
            dual_feasible_region stackedA c) := hDualUpper
    _ =
        sSup
          ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
            primal_feasible_region stackedA stackedb) := hDuality.symm
    _ = integer_program_value A₁ b₁ c (primal_feasible_region C d) := by
        rw [integer_program_value_eq_sSup, ← hRegion]

end LinearProgramming

namespace LagrangianRelaxation

variable {m n : ℕ}

/-- Adding the inequalities `A₂ *ᵥ x ≤ b₂` to the nonnegative polyhedron that already
imposes them leaves its feasible set unchanged. -/
lemma feasibleSet_eq_nonnegativePolyhedronLe
    (A₂ : Matrix (Fin m) (Fin n) ℝ)
    (b₂ : Fin m → ℝ) :
    lagrangian_integer_feasible_set A₂ b₂ (nonnegativePolyhedronLe A₂ b₂) =
      nonnegativePolyhedronLe A₂ b₂ := by
  -- Both sides encode the same inequalities; the Lagrangian feasible-set owner only repeats
  -- the easy-block row constraints.
  ext x
  rw [mem_lagrangian_integer_feasible_set_iff, mem_nonnegativePolyhedronLe_iff]
  constructor
  · intro hx
    exact hx.1
  · intro hx
    exact ⟨hx, hx.1⟩

/-- At multiplier zero, the Lagrangian relaxation of `A₂ *ᵥ x ≤ b₂` over its nonnegative
polyhedron has the usual linear programming value for objective `c`. -/
lemma relaxationValue_zero_eq_of_nonnegativePolyhedronLe
    (A₂ : Matrix (Fin m) (Fin n) ℝ)
    (b₂ : Fin m → ℝ)
    (c : Fin n → ℝ) :
    lagrangian_relaxation_value A₂ b₂ c (nonnegativePolyhedronLe A₂ b₂) 0 =
      integer_program_value A₂ b₂ c (nonnegativePolyhedronLe A₂ b₂) := by
  -- Rewrite both values as suprema over the same owner, then simplify the zero penalty.
  rw [lagrangian_relaxation_value_eq_sSup, integer_program_value_eq_sSup,
    feasibleSet_eq_nonnegativePolyhedronLe]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp

/-- If the real convex hull of `Q` is the nonnegative polyhedron defined by
`A₂ *ᵥ x ≤ b₂`, the extended-real Lagrangian dual value on `Q` equals the linear
programming value on that polyhedron for every objective `c`. -/
theorem dualValue_eq_lpValue_of_convexHull_eq
    (Q : Set (Fin n → ℝ))
    (A₂ : Matrix (Fin m) (Fin n) ℝ)
    (b₂ : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hQ : convexHull ℝ Q = nonnegativePolyhedronLe A₂ b₂) :
    dualValue A₂ b₂ c Q =
      integer_program_value A₂ b₂ c (nonnegativePolyhedronLe A₂ b₂) := by
  refine le_antisymm ?_ ?_
  · -- Evaluate the dual infimum at the feasible multiplier `λ = 0`.
    have hzero : (0 : Fin m → ℝ) ∈ Set.Ici (0 : Fin m → ℝ) := by
      intro i
      simp
    have hRelaxZero :
        lagrangian_relaxation_value A₂ b₂ c Q 0 ≤
          integer_program_value A₂ b₂ c (nonnegativePolyhedronLe A₂ b₂) := by
      -- Transport `z_LR(0)` across the convex-hull identity, then collapse the zero penalty.
      rw [relaxationValue_eq_convexHull A₂ b₂ c Q 0, hQ,
        relaxationValue_zero_eq_of_nonnegativePolyhedronLe A₂ b₂ c]
    have hdualZero :
        dualValue A₂ b₂ c Q ≤ lagrangian_relaxation_value A₂ b₂ c Q 0 := by
      rw [dualValue_eq_sInf]
      exact sInf_le ⟨(0 : Fin m → ℝ), hzero, rfl⟩
    exact hdualZero.trans hRelaxZero
  · -- Rewrite the LP side back to the convex hull and apply the generic weak-duality bound.
    rw [← hQ]
    exact convexHullValue_le_dualValue A₂ b₂ c Q

end LagrangianRelaxation
