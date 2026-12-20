/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.DualActiveSet.State
public import Mathlib.Order.Filter.Extr

/-!
# One-step transitions for the dual active-set method

The method starts at the unconstrained quadratic minimizer with empty
working set and zero multipliers. It stops when all residuals are
nonpositive or selects a constraint with maximal positive residual,
allowing ties.

With an entering constraint selected, the primal direction and dual
blocking ratios determine the transition. A zero primal direction leads
to infeasibility or a working-set deletion. A short step drops a blocking
constraint and retains the entering index. A full step reaches the
entering constraint, adds it to the working set and clears the index.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace DualActiveSet

variable {n m : ℕ}

/-- An initial stage is consistent and has `x₁ = -G⁻¹ g`, `f₁ = (1 / 2) gᵀ x₁`,
an empty working set, zero multiplier, and matrices `Ĝ₁ = G⁻¹` and `A₁^* = 0`. -/
structure DualMethodInitialization
    (P : DualMethodProblem n m) (s : DualMethodState n m) : Prop where
  consistent :
    IsDualMethodConsistentState P s
  x_eq :
    s.x = -P.Ginv.mulVec P.g
  objectiveValue_eq :
    s.objectiveValue = (1 / 2 : ℝ) * dotProduct P.g s.x
  workingSet_eq :
    s.workingSet = ∅
  multiplier_eq :
    s.multiplier = 0
  hatG_eq :
    s.hatG = P.Ginv
  aStar_eq :
    s.aStar = 0

/-- The residual-based stopping branch requires a consistent stage with no positive residual. -/
structure DualMethodTerminalStep
    (P : DualMethodProblem n m) (s : DualMethodState n m) : Prop where
  consistent :
    IsDualMethodConsistentState P s
  terminated :
    s.terminated P

/-- A consistent stage with no positive residual satisfies the residual-based stopping test. -/
def DualMethodTerminalStep.of_not_active
    {P : DualMethodProblem n m} {s : DualMethodState n m}
    (h : IsDualMethodConsistentState P s) (hInactive : ¬ s.active P) :
    DualMethodTerminalStep P s :=
  ⟨h, s.terminated_of_not_active P hInactive⟩

/-- Selection at a consistent stage chooses an index outside the working set whose
residual is positive and maximal and whose multiplier is zero. The choice allows ties. The
control transition records the index without changing the stage, and later pivots use that index. -/
structure DualMethodSelectionStep
    (P : DualMethodProblem n m)
    (s : DualMethodState n m)
    (entering : Fin m) : Prop where
  consistent :
    IsDualMethodConsistentState P s
  mostViolated :
    IsMaxOn (fun i : Fin m => P.residual s.x i) Set.univ entering
  entering_residual_pos :
    0 < P.residual s.x entering
  entering_multiplier_eq :
    s.multiplier entering = 0

/-- In a consistent control state with no remembered entering index, an index with a
positive maximal residual satisfies the selection criterion, including zero multiplier. -/
def DualMethodSelectionStep.ofControlState
    {P : DualMethodProblem n m} {c : DualMethodControlState n m}
    (h : IsDualMethodConsistentControlState P c) (hNone : c.entering = none)
    {entering : Fin m} (hPos : 0 < P.residual c.stage.x entering)
    (hMax : IsMaxOn (fun i : Fin m => P.residual c.stage.x i) Set.univ entering) :
    DualMethodSelectionStep P c.stage entering where
  consistent := h.stage_consistent
  mostViolated := hMax
  entering_residual_pos := hPos
  entering_multiplier_eq := by
    have hOutside := h.stage_consistent.not_mem_workingSet_of_residual_pos hPos
    exact (dualMethodMultiplierSupported_iff
      c.stage.workingSet c.entering c.stage.multiplier).mp h.multiplier_support entering
        (by simpa [hNone, Option.elim] using hOutside)

/-- An infeasible stop for a fixed entering index requires a consistent stage and a
positive entering residual. The computed primal direction is zero and the dual search vector
has no positive working-set component. -/
inductive DualMethodInfeasibleStep
    (P : DualMethodProblem n m)
    (s : DualMethodState n m)
    (entering : Fin m) : Prop where
  | mk
      (direction : EuclideanSpace ℝ (Fin n))
      (dualSearch : EuclideanSpace ℝ (Fin m))
      (consistent : IsDualMethodConsistentState P s)
      (entering_residual_pos : 0 < P.residual s.x entering)
      (direction_eq : direction = s.hatG.mulVec (P.constraint entering))
      (dualSearch_eq : dualSearch = s.aStar.mulVec (P.constraint entering))
      (infeasible :
        IsDualMethodInfeasibleState
          P s.x direction s.workingSet dualSearch) :
      DualMethodInfeasibleStep P s entering

/-- The `d_k = 0` pivot branch removes a blocking working-set index while leaving the primal
iterate fixed. -/
inductive DualMethodDropStep
    (P : DualMethodProblem n m)
    (s t : DualMethodState n m)
    (entering : Fin m) : Prop where
  | mk
      (leaving : Fin m)
      (α : ℝ)
      (direction : EuclideanSpace ℝ (Fin n))
      (dualSearch : EuclideanSpace ℝ (Fin m))
      (source_consistent : IsDualMethodConsistentState P s)
      (target_consistent : IsDualMethodConsistentState P t)
      (entering_residual_pos : 0 < P.residual s.x entering)
      (direction_eq : direction = s.hatG.mulVec (P.constraint entering))
      (dualSearch_eq : dualSearch = s.aStar.mulVec (P.constraint entering))
      (direction_zero : direction = 0)
      (leaving_spec :
        IsDualMethodLeavingIndex
          s.workingSet s.multiplier dualSearch α leaving)
      (x_eq : t.x = s.x)
      (objectiveValue_eq : t.objectiveValue = s.objectiveValue)
      (workingSet_eq : t.workingSet = s.workingSet.erase leaving)
      (multiplier_eq :
        t.multiplier =
          multiplierPivotUpdate s.multiplier dualSearch entering α) :
      DualMethodDropStep P s t entering

/-- A short step uses `hatAlpha = -r_p(x) / (Aineq d)_p` for entering index `p` and
direction `d`. It takes `stepSize = min α hatAlpha` strictly below `hatAlpha`, with `α` the
minimum blocking ratio, and removes the attaining index from the working set. -/
inductive DualMethodShortStep
    (P : DualMethodProblem n m)
    (s t : DualMethodState n m)
    (entering : Fin m) : Prop where
  | mk
      (leaving : Fin m)
      (α hatAlpha stepSize : ℝ)
      (direction : EuclideanSpace ℝ (Fin n))
      (dualSearch : EuclideanSpace ℝ (Fin m))
      (source_consistent : IsDualMethodConsistentState P s)
      (target_consistent : IsDualMethodConsistentState P t)
      (entering_residual_pos : 0 < P.residual s.x entering)
      (direction_eq : direction = s.hatG.mulVec (P.constraint entering))
      (dualSearch_eq : dualSearch = s.aStar.mulVec (P.constraint entering))
      (direction_ne_zero : direction ≠ 0)
      (leaving_spec :
        IsDualMethodLeavingIndex
          s.workingSet s.multiplier dualSearch α leaving)
      (hatAlpha_eq :
        hatAlpha =
          -(P.residual s.x entering) / (P.Aineq.mulVec direction) entering)
      (stepSize_eq : stepSize = min α hatAlpha)
      (stepSize_lt_hatAlpha : stepSize < hatAlpha)
      (x_eq : t.x = s.x + stepSize • direction)
      (objectiveValue_eq :
        t.objectiveValue =
          s.objectiveValue +
            stepSize * (P.Aineq.mulVec direction) entering *
              ((1 / 2 : ℝ) * stepSize + s.multiplier entering))
      (multiplier_eq :
        t.multiplier =
          multiplierPivotUpdate s.multiplier dualSearch entering stepSize)
      (workingSet_eq : t.workingSet = s.workingSet.erase leaving) :
      DualMethodShortStep P s t entering

/-- A full step uses `hatAlpha = -r_p(x) / (Aineq d)_p` for entering index `p` and
direction `d`, and inserts `p` into the working set. It requires either no positive working-set
component of the dual search vector or a minimum blocking ratio at least `hatAlpha`. -/
inductive DualMethodFullStep
    (P : DualMethodProblem n m)
    (s t : DualMethodState n m)
    (entering : Fin m) : Prop where
  | mk
      (hatAlpha : ℝ)
      (direction : EuclideanSpace ℝ (Fin n))
      (dualSearch : EuclideanSpace ℝ (Fin m))
      (source_consistent : IsDualMethodConsistentState P s)
      (target_consistent : IsDualMethodConsistentState P t)
      (entering_residual_pos : 0 < P.residual s.x entering)
      (direction_eq : direction = s.hatG.mulVec (P.constraint entering))
      (dualSearch_eq : dualSearch = s.aStar.mulVec (P.constraint entering))
      (direction_ne_zero : direction ≠ 0)
      (hatAlpha_eq :
        hatAlpha =
          -(P.residual s.x entering) / (P.Aineq.mulVec direction) entering)
      (blocking :
        (¬ HasPositiveWorkingComponent s.workingSet dualSearch) ∨
          ∃ α : ℝ, ∃ leaving : Fin m,
            IsDualMethodLeavingIndex
                s.workingSet s.multiplier dualSearch α leaving ∧
              hatAlpha ≤ α)
      (x_eq : t.x = s.x + hatAlpha • direction)
      (objectiveValue_eq :
        t.objectiveValue =
          s.objectiveValue +
            hatAlpha * (P.Aineq.mulVec direction) entering *
              ((1 / 2 : ℝ) * hatAlpha + s.multiplier entering))
      (multiplier_eq :
        t.multiplier =
          multiplierPivotUpdate s.multiplier dualSearch entering hatAlpha)
      (workingSet_eq : t.workingSet = insert entering s.workingSet) :
      DualMethodFullStep P s t entering

/-- An initialization target is a consistent control state with no remembered entering
index whose stage satisfies the initialization equations. -/
structure DualMethodInitControlStep
    (P : DualMethodProblem n m)
    (t : DualMethodControlState n m) : Prop where
  consistent : IsDualMethodConsistentControlState P t
  entering_none : t.entering = none
  initialization : DualMethodInitialization P t.stage

/-- An initialized stage gives a control initialization with no remembered entering index,
since the initial multiplier vanishes at every index. -/
def DualMethodInitialization.toInitControlStep
    {P : DualMethodProblem n m} {s : DualMethodState n m}
    (h : DualMethodInitialization P s) :
    DualMethodInitControlStep P (DualMethodControlState.atSelection s) where
  consistent := IsDualMethodConsistentControlState.atSelection h.consistent (by
    intro i _
    simpa only [h.multiplier_eq, PiLp.zero_apply])
  entering_none := rfl
  initialization := h

/-- A residual-based stop is a consistent control state with no remembered entering index
and a terminal stage. -/
structure DualMethodStopControlStep
    (P : DualMethodProblem n m)
    (s : DualMethodControlState n m) : Prop where
  consistent : IsDualMethodConsistentControlState P s
  entering_none : s.entering = none
  terminal : DualMethodTerminalStep P s.stage

/-- An infeasible stop is a consistent control state whose stage satisfies the
infeasibility test for its remembered entering index. -/
inductive DualMethodInfeasibleControlStep
    (P : DualMethodProblem n m)
    (s : DualMethodControlState n m) : Prop where
  | mk
      (entering : Fin m)
      (consistent : IsDualMethodConsistentControlState P s)
      (entering_eq : s.entering = some entering)
      (infeasible : DualMethodInfeasibleStep P s.stage entering) :
      DualMethodInfeasibleControlStep P s

/-- A selection transition from a control state with no remembered index records an
eligible entering index and leaves the stage unchanged. Both control states are consistent. -/
inductive DualMethodSelectControlStep
    (P : DualMethodProblem n m)
    (s t : DualMethodControlState n m) : Prop where
  | mk
      (entering : Fin m)
      (source_consistent : IsDualMethodConsistentControlState P s)
      (target_consistent : IsDualMethodConsistentControlState P t)
      (source_entering_none : s.entering = none)
      (target_entering_eq : t.entering = some entering)
      (stage_eq : t.stage = s.stage)
      (selection : DualMethodSelectionStep P s.stage entering) :
      DualMethodSelectControlStep P s t

/-- A drop transition between consistent control states keeps the remembered entering
index and performs the stage update that removes a blocking working-set index. -/
inductive DualMethodDropControlStep
    (P : DualMethodProblem n m)
    (s t : DualMethodControlState n m) : Prop where
  | mk
      (entering : Fin m)
      (source_consistent : IsDualMethodConsistentControlState P s)
      (target_consistent : IsDualMethodConsistentControlState P t)
      (source_entering_eq : s.entering = some entering)
      (target_entering_eq : t.entering = some entering)
      (drop : DualMethodDropStep P s.stage t.stage entering) :
      DualMethodDropControlStep P s t

/-- A short transition between consistent control states keeps the remembered entering
index and performs the short-step stage update. -/
inductive DualMethodShortControlStep
    (P : DualMethodProblem n m)
    (s t : DualMethodControlState n m) : Prop where
  | mk
      (entering : Fin m)
      (source_consistent : IsDualMethodConsistentControlState P s)
      (target_consistent : IsDualMethodConsistentControlState P t)
      (source_entering_eq : s.entering = some entering)
      (target_entering_eq : t.entering = some entering)
      (short : DualMethodShortStep P s.stage t.stage entering) :
      DualMethodShortControlStep P s t

/-- A full transition between consistent control states performs the full-step stage
update and clears the remembered index for the next selection phase. -/
inductive DualMethodFullControlStep
    (P : DualMethodProblem n m)
    (s t : DualMethodControlState n m) : Prop where
  | mk
      (entering : Fin m)
      (source_consistent : IsDualMethodConsistentControlState P s)
      (target_consistent : IsDualMethodConsistentControlState P t)
      (source_entering_eq : s.entering = some entering)
      (target_entering_none : t.entering = none)
      (full : DualMethodFullStep P s.stage t.stage entering) :
      DualMethodFullControlStep P s t

/-- The one-step dual active-set relation uses an absent starting state for initialization
and an absent ending state for termination. A present control state with no entering index may
stop on the residual test or select an index without changing its stage. With a remembered index,
it may stop infeasibly, take a drop or short step keeping that index, or take a full step and
clear the index for the next selection phase. A pair of absent states admits no transition. -/
def IsDualMethodStep
    (P : DualMethodProblem n m)
    (source target : Option (DualMethodControlState n m)) : Prop :=
  match source, target with
  | none, some s =>
      DualMethodInitControlStep P s
  | some s, none =>
      DualMethodStopControlStep P s ∨
        DualMethodInfeasibleControlStep P s
  | some s, some t =>
      DualMethodSelectControlStep P s t ∨
        DualMethodDropControlStep P s t ∨
        DualMethodShortControlStep P s t ∨
        DualMethodFullControlStep P s t
  | none, none => False

/-- The one-step relation is equivalent to the corresponding initialization, stopping, or
update conditions for each pair of optional control states. -/
theorem isDualMethodStep_iff
    (P : DualMethodProblem n m)
    (source target : Option (DualMethodControlState n m)) :
    IsDualMethodStep P source target ↔
      match source, target with
      | none, some s =>
          IsDualMethodConsistentControlState P s ∧
            s.entering = none ∧
            DualMethodInitialization P s.stage
      | some s, none =>
          (IsDualMethodConsistentControlState P s ∧
            s.entering = none ∧
            DualMethodTerminalStep P s.stage) ∨
            ∃ entering : Fin m,
              IsDualMethodConsistentControlState P s ∧
                s.entering = some entering ∧
                DualMethodInfeasibleStep P s.stage entering
      | some s, some t =>
          (∃ entering : Fin m,
              IsDualMethodConsistentControlState P s ∧
                IsDualMethodConsistentControlState P t ∧
                s.entering = none ∧
                t.entering = some entering ∧
                t.stage = s.stage ∧
                DualMethodSelectionStep P s.stage entering) ∨
            (∃ entering : Fin m,
              IsDualMethodConsistentControlState P s ∧
                IsDualMethodConsistentControlState P t ∧
                s.entering = some entering ∧
                t.entering = some entering ∧
                DualMethodDropStep P s.stage t.stage entering) ∨
            (∃ entering : Fin m,
              IsDualMethodConsistentControlState P s ∧
                IsDualMethodConsistentControlState P t ∧
                s.entering = some entering ∧
                t.entering = some entering ∧
                DualMethodShortStep P s.stage t.stage entering) ∨
            ∃ entering : Fin m,
              IsDualMethodConsistentControlState P s ∧
                IsDualMethodConsistentControlState P t ∧
                s.entering = some entering ∧
                t.entering = none ∧
                DualMethodFullStep P s.stage t.stage entering
      | none, none => False := by
  cases source with
  | none =>
      cases target with
      | none =>
          exact Iff.rfl
      | some t =>
          constructor
          · intro h
            exact ⟨h.consistent, h.entering_none, h.initialization⟩
          · rintro ⟨hConsistent, hEntering, hInitialization⟩
            exact ⟨hConsistent, hEntering, hInitialization⟩
  | some s =>
      cases target with
      | none =>
          constructor
          · intro h
            rcases h with hStop | hInfeasible
            · exact Or.inl ⟨hStop.consistent, hStop.entering_none, hStop.terminal⟩
            · rcases hInfeasible with ⟨entering, hConsistent, hEntering, hStep⟩
              exact Or.inr ⟨entering, hConsistent, hEntering, hStep⟩
          · intro h
            rcases h with hStop | hInfeasible
            · rcases hStop with ⟨hConsistent, hEntering, hTerminal⟩
              exact Or.inl ⟨hConsistent, hEntering, hTerminal⟩
            · rcases hInfeasible with ⟨entering, hConsistent, hEntering, hStep⟩
              exact Or.inr ⟨entering, hConsistent, hEntering, hStep⟩
      | some t =>
          constructor
          · intro h
            rcases h with hSelect | hDrop | hShort | hFull
            · rcases hSelect with
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStage, hStep⟩
              exact Or.inl
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStage, hStep⟩
            · rcases hDrop with
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
              exact Or.inr <| Or.inl
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
            · rcases hShort with
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
              exact Or.inr <| Or.inr <| Or.inl
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
            · rcases hFull with
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
              exact Or.inr <| Or.inr <| Or.inr
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
          · intro h
            rcases h with hSelect | hRest
            · rcases hSelect with
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStage, hStep⟩
              exact Or.inl
                ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStage, hStep⟩
            · rcases hRest with hDrop | hRest
              · rcases hDrop with
                  ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
                exact Or.inr <| Or.inl
                  ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
              · rcases hRest with hShort | hFull
                · rcases hShort with
                    ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
                  exact Or.inr <| Or.inr <| Or.inl
                    ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
                · rcases hFull with
                    ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩
                  exact Or.inr <| Or.inr <| Or.inr
                    ⟨entering, hSource, hTarget, hSourceEntering, hTargetEntering, hStep⟩

end DualActiveSet
