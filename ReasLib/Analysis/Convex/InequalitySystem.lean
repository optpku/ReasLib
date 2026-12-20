/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Sublevel
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.RecessionCone.Calculus
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Convex inequality systems and their feasible sets

`ConvexInequalitySystem` encodes weak and strict extended-real convex
inequalities on a finite-dimensional real coordinate space. Its solution set
is an intersection of weak and strict sublevel sets and is therefore convex.
With only weak inequalities and closed real-height epigraphs, the solution
set is also closed.

For a consistent system of closed convex weak inequalities, the recession
cone of the feasible set is the intersection of the recession cones of the
individual zero sublevel sets.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 21 and 27.
-/

@[expose] public section

/-- A system of convex inequalities on `ℝ^n` is given by index sets
`I₁, I₂ ⊆ I` with `I = I₁ ∪ I₂`, extended-real bounds `αᵢ`, and convex functions
`fᵢ : ℝ^n → EReal`; the inequalities are of the form `fᵢ(x) ≤ αᵢ` for `i ∈ I₁` and
`fᵢ(x) < αᵢ` for `i ∈ I₂`. -/
structure ConvexInequalitySystem (n : ℕ) where
  idx : Type
  I1 : Set idx
  I2 : Set idx
  cover : I1 ∪ I2 = Set.univ
  alpha : idx → EReal
  f : idx → (Fin n → ℝ) → EReal
  convex_f : ∀ i : idx, ConvexFunction (f i)

/-- The pointwise satisfaction predicate for a system of convex inequalities. -/
def ConvexInequalitySystem.Satisfies {n : ℕ} (S : ConvexInequalitySystem n)
    (x : Fin n → ℝ) : Prop :=
  (∀ i : S.idx, i ∈ S.I1 → S.f i x ≤ S.alpha i) ∧
    (∀ i : S.idx, i ∈ S.I2 → S.f i x < S.alpha i)

/-- The solution set of a system of convex inequalities is the
intersection of the convex level sets `{x | fᵢ(x) ≤ αᵢ}` for `i ∈ I₁` and
`{x | fᵢ(x) < αᵢ}` for `i ∈ I₂`. -/
def ConvexInequalitySystem.solutionSet {n : ℕ} (S : ConvexInequalitySystem n) :
    Set (Fin n → ℝ) :=
  (⋂ i : S.I1, {x : Fin n → ℝ | S.f i.1 x ≤ S.alpha i.1}) ∩
    ⋂ i : S.I2, {x : Fin n → ℝ | S.f i.1 x < S.alpha i.1}


namespace ConvexInequalitySystem

/-- A point belongs to the solution set exactly when it satisfies both families of
inequalities. -/
theorem mem_solutionSet {n : ℕ} (S : ConvexInequalitySystem n) {x : Fin n → ℝ} :
    x ∈ S.solutionSet ↔ S.Satisfies x := by
  change (_ ∧ _) ↔ S.Satisfies x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Satisfies]

/-- The solution set is convex, as an intersection of weak and strict convex sublevel sets. -/
theorem convex_solutionSet {n : ℕ} (S : ConvexInequalitySystem n) :
    Convex ℝ S.solutionSet := by
  exact (convex_iInter fun i : S.I1 =>
    (convexFunction_level_sets_convex (S.convex_f i.1) (S.alpha i.1)).2).inter
    (convex_iInter fun i : S.I2 =>
      (convexFunction_level_sets_convex (S.convex_f i.1) (S.alpha i.1)).1)

/-- The feasible set equals an intersection of weak constraints
when `I₂ = ∅`. -/
private theorem satisfyingSet_eq_iInter_of_no_strict {n : ℕ}
    (S : ConvexInequalitySystem n) (hI2 : S.I2 = ∅) :
    {x : Fin n → ℝ | S.Satisfies x} = ⋂ i : S.idx, {x : Fin n → ℝ | S.f i x ≤ S.alpha i} := by
  ext x
  constructor
  · intro hx
    -- Once `I₁ = univ`, every index contributes a weak inequality constraint.
    have hI1 : S.I1 = Set.univ :=
      by simpa [hI2] using S.cover
    refine Set.mem_iInter.2 ?_
    intro i
    have hiI1 : i ∈ S.I1 := by
      simp [hI1]
    exact hx.1 i hiI1
  · intro hx
    -- The intersection gives all weak inequalities; the strict part is vacuous.
    refine And.intro ?_ ?_
    · intro i _
      exact Set.mem_iInter.1 hx i
    · intro i hiI2
      simp [hI2] at hiI2

/-- The feasible set is closed when all real-height epigraphs are closed and the
system has no strict inequalities. -/
theorem isClosed_setOf_satisfies_of_no_strict {n : ℕ}
    (S : ConvexInequalitySystem n)
    (hclosed : ∀ i : S.idx, IsClosed (realEpigraph (S.f i)))
    (hI2 : S.I2 = ∅) :
    IsClosed {x : Fin n → ℝ | S.Satisfies x} := by
  rw [satisfyingSet_eq_iInter_of_no_strict S hI2]
  apply isClosed_iInter
  intro i
  have hlsc := (lowerSemicontinuous_iff_isClosed_real_epigraph (S.f i)).2 (hclosed i)
  exact (lowerSemicontinuous_iff_isClosed_preimage (f := S.f i)).1 hlsc (S.alpha i)

end ConvexInequalitySystem

namespace ERealFunction

/-- The feasible set cut out by the inequalities `fi i x ≤ 0` for all indices `i`. -/
def inequalityFeasibleSet {n : ℕ} {ι : Type*}
    (fi : ι → (Fin n → ℝ) → EReal) : Set (Fin n → ℝ) :=
  {x | ∀ i, fi i x ≤ (0 : EReal)}

/-- The feasible set of a closed convex family is its intersection of zero sublevels
and is itself closed and convex. -/
theorem inequalityFeasibleSet_iInter_closedConvex {n : ℕ} {ι : Type*}
    (fi : ι → (Fin n → ℝ) → EReal)
    (hfi : ∀ i, ClosedConvexFunction (fi i)) :
    inequalityFeasibleSet fi = ⋂ i, realSublevelSet (fi i) 0 ∧
      IsClosed (inequalityFeasibleSet fi) ∧ Convex ℝ (inequalityFeasibleSet fi) := by
  have heq : inequalityFeasibleSet fi = ⋂ i, realSublevelSet (fi i) 0 := by
    ext x
    simp [inequalityFeasibleSet]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact ⟨isClosed_iInter fun i => (sublevel_closed_convex_of_closedConvex (hfi i) 0).1,
    convex_iInter fun i => (sublevel_closed_convex_of_closedConvex (hfi i) 0).2⟩

/-- For a consistent closed convex system, the feasible-set recession cone is the
intersection of the recession cones of the zero sublevels. -/
theorem rayRecessionCone_inequalityFeasibleSet {n : ℕ} {ι : Type*}
    (fi : ι → (Fin n → ℝ) → EReal)
    (hfi : ∀ i, ClosedConvexFunction (fi i))
    (hne : (inequalityFeasibleSet fi).Nonempty) :
    Set.rayRecessionCone ℝ (inequalityFeasibleSet fi) =
      ⋂ i, Set.rayRecessionCone ℝ (realSublevelSet (fi i) 0) := by
  have heq := (inequalityFeasibleSet_iInter_closedConvex fi hfi).1
  rw [heq] at hne ⊢
  exact recessionCone_iInter_eq_iInter _
    (fun i => (sublevel_closed_convex_of_closedConvex (hfi i) 0).1)
    (fun i => (sublevel_closed_convex_of_closedConvex (hfi i) 0).2) hne

end ERealFunction
