/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.Intermediate
import ReasLib.Analysis.Convex.Conjugate.Indicator

/-! # A zero multiplier on a singleton-indicator constraint -/

@[expose] public section

open scoped BigOperators Matrix

namespace IntermediateProgram.ZeroMultiplierExample

/-- A one-dimensional intermediate program with zero head function and affine data,
and one constraint given by the extended-real indicator of the origin. -/
noncomputable def data : Data 1 1 1 (fun _ : Fin 1 => 1) :=
  { h0 := fun _ : Fin 1 → ℝ => (0 : EReal)
    A0 := 0
    a0 := 0
    a0Star := 0
    α0 := 0
    h := fun _ : Fin 1 => extendedIndicator ({0} : Set (Fin 1 → ℝ))
    A := fun _ : Fin 1 => 0
    a := fun _ : Fin 1 => 0
    aStar := fun _ : Fin 1 => 0
    α := fun _ : Fin 1 => 0 }

/-- The dual perturbation with zero multiplier and head covector, and with constraint
covector equal to the constant-one vector. -/
def dual : DualParameter 1 1 1 (fun _ : Fin 1 => 1) :=
  { vStar := fun _ : Fin 1 => 0
    p0 := 0
    p := fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)) }

/-- The primal perturbation with zero threshold and zero translations in both blocks. -/
def primal : Parameter 1 1 1 (fun _ : Fin 1 => 1) :=
  { v := fun _ : Fin 1 => 0
    p0 := 0
    p := fun _ : Fin 1 => 0 }

/-- The zero-multiplier dual perturbation is feasible at the zero primal covector:
its multiplier is nonnegative and the affine balance equation has both sides zero. -/
lemma dual_feasible :
    dualFeasible data (0 : Fin 1 → ℝ) dual := by
  -- Every affine datum vanishes, so feasibility reduces to the trivial equations `0 ≤ 0` and
  -- `0 = 0`.
  simp [dualFeasible, data, dual]

/-- Scaling the singleton indicator by the zero multiplier gives the constant-zero
function, including outside the effective domain of the constraint. -/
lemma scaledConstraint_eq_zero :
    (fun y => (dual.vStar 0 : EReal) * data.h 0 y) =
      (fun _ : Fin 1 → ℝ => (0 : EReal)) := by
  funext y
  -- The multiplier is zero, so every value of the scaled constraint term vanishes.
  simp [dual]

/-- The explicit dual objective is `⊥`: the head conjugate is zero at the origin
and the conjugate of the zero-scaled constraint is `⊤` at the nonzero constraint covector. -/
lemma dualObjective_eq_bot :
    dualObjective data dual = (⊥ : EReal) := by
  have hOneNeZero :
      (fun _ : Fin 1 => (1 : ℝ)) ≠ (0 : Fin 1 → ℝ) := by
    -- The unique coordinate of the witness covector is `1`, so it cannot be the zero function.
    intro hone
    have hcoord := congrFun hone 0
    exact one_ne_zero hcoord
  -- The head conjugate is evaluated at zero and the zero-scaled constraint conjugate at one.
  rw [dualObjective, Fin.sum_univ_one, scaledConstraint_eq_zero]
  have hIndicator :
      extendedIndicator ({0} : Set (Fin 1 → ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = (⊤ : EReal) :=
    extendedIndicator_of_not_mem (by simpa using hOneNeZero)
  simp [data, dual, ERealConvex.fenchelConjugate_const_zero, hIndicator]

/-- At any primal point, feasibility is equivalent to the constraint translation
being zero and the real threshold being nonnegative. A nonzero translation gives the
indicator value `⊤`, which exceeds every real threshold. -/
lemma mem_feasibleSet_iff
    (w : Parameter 1 1 1 (fun _ : Fin 1 => 1))
    (x : Fin 1 → ℝ) :
    x ∈ feasibleSet data w ↔ w.p 0 = 0 ∧ 0 ≤ w.v 0 := by
  rw [IntermediateProgram.mem_feasibleSet]
  have hconstraint (i : Fin 1) :
      data.h i ((data.A i).mulVec x + data.a i - w.p i) +
          (((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal) ≤
        (w.v i : EReal) ↔
      extendedIndicator ({0} : Set (Fin 1 → ℝ)) (-w.p i) ≤ (w.v i : EReal) := by
    simp [data]
  constructor
  · intro hx
    have hineq := (hconstraint 0).1 (hx 0)
    have hpzero : w.p 0 = 0 := by
      by_contra hpzero
      have hnot : -w.p 0 ∉ ({0} : Set (Fin 1 → ℝ)) := by
        simpa using neg_ne_zero.mpr hpzero
      -- A nonzero shift gives `⊤`, which cannot be bounded by the finite threshold.
      rw [extendedIndicator_of_not_mem hnot] at hineq
      simp at hineq
    have hmem : -w.p 0 ∈ ({0} : Set (Fin 1 → ℝ)) := by simp [hpzero]
    rw [extendedIndicator_of_mem hmem] at hineq
    exact ⟨hpzero, by exact_mod_cast hineq⟩
  · rintro ⟨hpzero, hvnonneg⟩ i
    rw [Subsingleton.elim i (0 : Fin 1)]
    apply (hconstraint 0).2
    -- With zero shift the indicator vanishes, leaving exactly the threshold inequality.
    have hmem : -w.p 0 ∈ ({0} : Set (Fin 1 → ℝ)) := by simp [hpzero]
    rw [extendedIndicator_of_mem hmem]
    exact_mod_cast hvnonneg

/-- Every value in the adjoint infimum is nonnegative. On the feasible set the
constraint translation and hence the pairing vanish. Outside it the indicator gives `⊤`. -/
private lemma integrand_nonneg
    (q : Parameter 1 1 1 (fun _ : Fin 1 => 1) × (Fin 1 → ℝ)) :
    (0 : EReal) ≤
      bifunction data q.1 q.2 -
        ((q.2 ⬝ᵥ (0 : Fin 1 → ℝ) : ℝ) : EReal) +
        (dualPairing q.1 dual : EReal) := by
  rcases q with ⟨w, x⟩
  by_cases hx : x ∈ feasibleSet data w
  · have hpzero := ((mem_feasibleSet_iff w x).1 hx).1
    have hIndicatorZero : extendedIndicator (feasibleSet data w) x = (0 : EReal) :=
      extendedIndicator_of_mem hx
    -- On the feasible branch, the indicator term vanishes and the same feasibility condition has
    -- already forced the dual pairing contribution `p₁` to be zero.
    rw [bifunction, hIndicatorZero]
    simp [dualPairing, data, dual, hpzero]
  · -- Outside the feasible set the bifunction is `+∞`, so the whole integrand is `+∞`.
    have hIndicatorTop : extendedIndicator (feasibleSet data w) x = (⊤ : EReal) :=
      extendedIndicator_of_not_mem hx
    rw [bifunction, hIndicatorTop]
    simp [dualPairing, data, dual]

/-- The adjoint at the zero primal covector and the zero-multiplier dual perturbation
is zero. The zero primal perturbation and zero point attain the nonnegative lower bound. -/
lemma adjoint_eq_zero :
    adjoint data (0 : Fin 1 → ℝ) dual = (0 : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [adjoint]
    -- The zero perturbation parameter and zero primal point realize the value `0` inside the
    -- defining infimum.
    refine sInf_le ?_
    refine ⟨(primal, (0 : Fin 1 → ℝ)), ?_⟩
    have hx : (0 : Fin 1 → ℝ) ∈ feasibleSet data primal :=
      (mem_feasibleSet_iff primal 0).2 (by simp [primal])
    change bifunction data primal 0 - _ + _ = 0
    rw [bifunction, extendedIndicator_of_mem hx]
    simp [dualPairing, data, dual, primal]
  · rw [adjoint]
    -- The previous nonnegativity computation shows that `0` is a lower bound for the entire
    -- infimum range.
    refine le_sInf ?_
    rintro _ ⟨q, rfl⟩
    exact integrand_nonneg q

/-- At the zero primal covector and the displayed dual perturbation, the adjoint
is zero while the explicit dual objective is `⊥`. -/
lemma adjoint_ne_dualObjective :
    adjoint data (0 : Fin 1 → ℝ) dual ≠ dualObjective data dual := by
  -- The two closed-form computations reduce the contradiction to `0 ≠ -∞`.
  rw [adjoint_eq_zero, dualObjective_eq_bot]
  simp

/-- For the zero-multiplier dual perturbation at the zero primal covector, dual
feasibility does not imply equality of the adjoint and explicit dual objective. -/
lemma not_feasible_branch :
    ¬ (dualFeasible data (0 : Fin 1 → ℝ) dual →
      adjoint data (0 : Fin 1 → ℝ) dual = dualObjective data dual) := by
  intro hFeasibleBranch
  exact adjoint_ne_dualObjective (hFeasibleBranch dual_feasible)

end IntermediateProgram.ZeroMultiplierExample
