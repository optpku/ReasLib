/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.BranchAndBound
public import ReasLib.Optimization.Constraints.MixedCut
public import Mathlib.Data.Set.Finite.Basic

/-!
# Branch-and-cut for mixed-integer linear programs

A cut-strengthening step intersects an active LP relaxation with finitely
many halfspaces that are valid for the mixed-integer feasible set and
strictly violated at the selected LP maximizer. Branching by additional
constraints is available when that maximizer is mixed-integer infeasible
and cut strengthening is unavailable there. The transition relation also
includes infeasibility pruning, bound pruning, and incumbent updates.

A certified run starts from the root LP relaxation and requires incumbent
consistency and a valid transition at each nonterminal stage.
-/

public section

namespace MilpBranchAndCut

open MilpBranchAndBound

variable {m n p : ℕ}

/-- Cut strengthening is available at `xy` if some mixed cut is valid on `P.feasibleSet`
and is strictly violated at `xy`. -/
@[expose] def cutStrengtheningAvailable
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) : Prop :=
  ∃ cut : MixedCut n p, cut.cutsAt P.feasibleSet xy

/-- The availability of cut strengthening at `xy` is equivalent to the existence of a nonempty
finite cut family whose members all cut `P.feasibleSet` at `xy`. -/
theorem cutStrengtheningAvailable_iff_exists_nonemptyCuts
    (P : MixedIntegerLinearProgram m n p)
    (xy : MixedRealPoint n p) :
    cutStrengtheningAvailable P xy ↔
      ∃ cuts : Set (MixedCut n p), cuts.Finite ∧ cuts.Nonempty ∧
        ∀ cut ∈ cuts, cut.cutsAt P.feasibleSet xy := by
  constructor
  · rintro ⟨cut, hcut⟩
    refine ⟨{cut}, Set.finite_singleton cut, Set.singleton_nonempty cut, ?_⟩
    intro cut' hmem
    obtain rfl := Set.mem_singleton_iff.mp hmem
    exact hcut
  · rintro ⟨cuts, -, hcuts_nonempty, hcuts⟩
    rcases hcuts_nonempty with ⟨cut, hmem⟩
    exact ⟨cut, hcuts cut hmem⟩

/-- A cut-strengthening step selects an active node where `xy` attains the LP maximum,
which strictly exceeds the stored lower bound. It replaces that node, up to permutation of
the active list, by its intersection with a finite nonempty family of cut halfspaces valid
on `P.feasibleSet` and strictly violated at `xy`. The stored lower bound and incumbent
are preserved. -/
@[expose] def strengthenByCuts
    (P : MixedIntegerLinearProgram m n p)
    (σ τ : State n p) : Prop :=
  ∃ pre node suffix xy z cuts,
    σ.activeNodes = pre ++ node :: suffix ∧
      xy ∈ node ∧
      IsGreatest (P.objectiveValue '' node) z ∧
      P.objectiveValue xy = z ∧
      σ.lowerBound < z ∧
      cuts.Finite ∧
      cuts.Nonempty ∧
      (∀ cut ∈ cuts, cut.cutsAt P.feasibleSet xy) ∧
      List.Perm τ.activeNodes (MixedCut.applyCuts node cuts :: pre ++ suffix) ∧
      τ.lowerBound = σ.lowerBound ∧
      τ.incumbent = σ.incumbent

/-- Cut strengthening is equivalent to selecting an active node with an attained LP
maximum above the stored lower bound and a finite nonempty family of valid cuts violated at
that maximizer. The active list is updated by `MixedCut.applyCuts` up to permutation, and
the stored lower bound and incumbent are preserved. -/
theorem strengthenByCuts_iff
    (P : MixedIntegerLinearProgram m n p)
    (σ τ : State n p) :
    strengthenByCuts P σ τ ↔
      ∃ pre node suffix xy z cuts,
        σ.activeNodes = pre ++ node :: suffix ∧
          xy ∈ node ∧
          IsGreatest (P.objectiveValue '' node) z ∧
          P.objectiveValue xy = z ∧
          σ.lowerBound < z ∧
          cuts.Finite ∧
          cuts.Nonempty ∧
          (∀ cut ∈ cuts, cut.cutsAt P.feasibleSet xy) ∧
          List.Perm τ.activeNodes (MixedCut.applyCuts node cuts :: pre ++ suffix) ∧
          τ.lowerBound = σ.lowerBound ∧
          τ.incumbent = σ.incumbent :=
  Iff.rfl

/-- Branching by added constraints replaces a selected node by admissible children, up to
permutation of the active list. The selected LP maximizer is MILP-infeasible, its objective
value strictly exceeds the stored lower bound, and no cut valid on `P.feasibleSet` is
strictly violated at that point. The stored lower bound and incumbent are preserved. -/
@[expose] def branchByAdditionalConstraintsWhenNoCut
    (P : MixedIntegerLinearProgram m n p)
    (σ τ : State n p) : Prop :=
  ∃ pre node suffix xy z children,
    σ.activeNodes = pre ++ node :: suffix ∧
      xy ∈ node ∧
      IsGreatest (P.objectiveValue '' node) z ∧
      P.objectiveValue xy = z ∧
      xy ∉ P.feasibleSet ∧
      σ.lowerBound < z ∧
      ¬ cutStrengtheningAvailable P xy ∧
      admissibleChildren P node xy children ∧
      List.Perm τ.activeNodes (children ++ pre ++ suffix) ∧
      τ.lowerBound = σ.lowerBound ∧
      τ.incumbent = σ.incumbent

/-- The branching fallback is equivalent to the ordinary branching witness conditions
together with unavailability of cut strengthening at the same LP maximizer that the
admissible children exclude. -/
theorem branchByAdditionalConstraintsWhenNoCut_iff
    (P : MixedIntegerLinearProgram m n p)
    (σ τ : State n p) :
    branchByAdditionalConstraintsWhenNoCut P σ τ ↔
      ∃ pre node suffix xy z children,
        σ.activeNodes = pre ++ node :: suffix ∧
          xy ∈ node ∧
          IsGreatest (P.objectiveValue '' node) z ∧
          P.objectiveValue xy = z ∧
          xy ∉ P.feasibleSet ∧
          σ.lowerBound < z ∧
          ¬ cutStrengtheningAvailable P xy ∧
          admissibleChildren P node xy children ∧
          List.Perm τ.activeNodes (children ++ pre ++ suffix) ∧
          τ.lowerBound = σ.lowerBound ∧
          τ.incumbent = σ.incumbent :=
  Iff.rfl

/-- A branching step at an LP maximizer that admits no cut is a branching step by added
constraints. -/
theorem branchByAdditionalConstraintsWhenNoCut_imp_branchByAdditionalConstraints
    {P : MixedIntegerLinearProgram m n p}
    {σ τ : State n p}
    (h : branchByAdditionalConstraintsWhenNoCut P σ τ) :
    branchByAdditionalConstraints P σ τ := by
  rcases h with ⟨pre, node, suffix, xy, z, children, hNodes, hxy, hz, hObj, hNotFeasible,
    hLower, _, hChildren, hPerm, hτLower, hτIncumbent⟩
  exact ⟨pre, node, suffix, xy, z, children, hNodes, hxy, hz, hObj, hNotFeasible, hLower,
    hChildren, hPerm, hτLower, hτIncumbent⟩

/-- One nonterminal branch-and-cut transition is infeasibility pruning, LP-bound pruning,
an incumbent update, cut strengthening, or branching by added constraints when no cut
strengthening is available at the selected LP maximizer. -/
@[expose] def stagewiseClause
    (P : MixedIntegerLinearProgram m n p)
    (σ τ : State n p) : Prop :=
  pruneByInfeasibility σ τ ∨
    pruneByLpBound P σ τ ∨
    updateIncumbent P σ τ ∨
    strengthenByCuts P σ τ ∨
    branchByAdditionalConstraintsWhenNoCut P σ τ

/-- The branch-and-cut relation is equivalent to the disjunction of infeasibility pruning,
LP-bound pruning, incumbent update, cut strengthening, and branching when cut strengthening
is unavailable at the selected LP maximizer. -/
theorem stagewiseClause_iff
    (P : MixedIntegerLinearProgram m n p)
    (σ τ : State n p) :
    stagewiseClause P σ τ ↔
      pruneByInfeasibility σ τ ∨
        pruneByLpBound P σ τ ∨
        updateIncumbent P σ τ ∨
        strengthenByCuts P σ τ ∨
        branchByAdditionalConstraintsWhenNoCut P σ τ :=
  Iff.rfl

/-- `IsAlgorithm P run` certifies a stage-indexed branch-and-cut run for the MILP `P`: the run starts from the root LP relaxation with
lower bound `⊥` and no incumbent, preserves the incumbent-consistency invariant, and each
nonterminal stage satisfies the branch-and-cut stagewise clause. -/
structure IsAlgorithm
    (P : MixedIntegerLinearProgram m n p)
    (run : ℕ → State n p) : Prop
where
  initialRun : run 0 = initial P.lpRelaxation ⊥ none
  incumbentInvariant :
    ∀ k,
      incumbentSpec
        P.feasibleSet P.integerObjective P.continuousObjective
        (run k).lowerBound (run k).incumbent
  stagewiseStep :
    ∀ k, (run k).activeNodes ≠ [] → MilpBranchAndCut.stagewiseClause P (run k) (run (k + 1))

namespace IsAlgorithm

/-- The initial active-node list of a certified branch-and-cut run is the singleton list containing the
root LP relaxation. -/
@[simp] theorem initialActiveNodes
    {P : MixedIntegerLinearProgram m n p}
    {run : ℕ → State n p}
    (hAlgorithm : IsAlgorithm P run) :
    (run 0).activeNodes = [P.lpRelaxation] := by
  simp [hAlgorithm.initialRun]

/-- The initial lower bound of a certified branch-and-cut run is `⊥`. -/
@[simp] theorem initialLowerBound
    {P : MixedIntegerLinearProgram m n p}
    {run : ℕ → State n p}
    (hAlgorithm : IsAlgorithm P run) :
    (run 0).lowerBound = ⊥ := by
  simp [hAlgorithm.initialRun]

/-- The initial incumbent stored by a certified branch-and-cut run is `none`. -/
@[simp] theorem initialIncumbent_eq
    {P : MixedIntegerLinearProgram m n p}
    {run : ℕ → State n p}
    (hAlgorithm : IsAlgorithm P run) :
    (run 0).incumbent = none := by
  simp [hAlgorithm.initialRun]

/-- At stage zero of a certified branch-and-cut run, the incumbent specification holds
with lower bound `⊥` and incumbent `none`. -/
theorem initialIncumbent
    {P : MixedIntegerLinearProgram m n p}
    {run : ℕ → State n p}
    (hAlgorithm : IsAlgorithm P run) :
    incumbentSpec P.feasibleSet P.integerObjective P.continuousObjective ⊥ none := by
  rw [← hAlgorithm.initialLowerBound, ← hAlgorithm.initialIncumbent_eq]
  exact hAlgorithm.incumbentInvariant 0

end IsAlgorithm

/-- Root initialization, incumbent consistency at every stage, and the branch-and-cut
transition at each stage with active nodes certify a branch-and-cut run. -/
def IsAlgorithm.ofClauses
    {P : MixedIntegerLinearProgram m n p}
    {run : ℕ → State n p}
    (h_initialRun : run 0 = initial P.lpRelaxation ⊥ none)
    (h_incumbentInvariant :
      ∀ k,
        incumbentSpec
          P.feasibleSet P.integerObjective P.continuousObjective
          (run k).lowerBound (run k).incumbent)
    (h_stagewiseStep :
      ∀ k, (run k).activeNodes ≠ [] → MilpBranchAndCut.stagewiseClause P (run k) (run (k + 1))) :
    IsAlgorithm P run where
  initialRun := h_initialRun
  incumbentInvariant := h_incumbentInvariant
  stagewiseStep := h_stagewiseStep

/-- A run is a certified branch-and-cut run exactly when it starts at the root relaxation
with lower bound `⊥` and no incumbent, satisfies incumbent consistency at every stage,
and takes a branch-and-cut step at each stage with active nodes. The stage-zero
incumbent specification follows by `IsAlgorithm.initialIncumbent`. -/
theorem isAlgorithm_iff
    (P : MixedIntegerLinearProgram m n p)
    (run : ℕ → State n p) :
    IsAlgorithm P run ↔
      run 0 = initial P.lpRelaxation ⊥ none ∧
        (∀ k,
          incumbentSpec
            P.feasibleSet P.integerObjective P.continuousObjective
            (run k).lowerBound (run k).incumbent) ∧
        (∀ k, (run k).activeNodes ≠ [] → MilpBranchAndCut.stagewiseClause P (run k) (run (k + 1))) := by
  constructor
  · intro hAlgorithm
    exact ⟨hAlgorithm.initialRun, hAlgorithm.incumbentInvariant, hAlgorithm.stagewiseStep⟩
  · rintro ⟨h_initialRun, h_incumbentInvariant, h_stagewiseStep⟩
    exact IsAlgorithm.ofClauses h_initialRun h_incumbentInvariant h_stagewiseStep

end MilpBranchAndCut
