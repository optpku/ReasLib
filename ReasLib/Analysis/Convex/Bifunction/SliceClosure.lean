/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Orientation
public import ReasLib.Topology.Semicontinuity.BallEnvelope
import ReasLib.Topology.Semicontinuity.BallEnvelope.FixedPoint
public import ReasLib.Analysis.Convex.FunctionClosure

/-!
# Coordinatewise closures of saddle functions

The lower and upper ball envelopes act on sections in either coordinate. The
module also defines closures using the scalar convex closure and its concave
counterpart. Lower and upper saddle closedness are fixed-point conditions for
opposite orders of the coordinate envelopes, with the coordinates chosen by
the saddle orientation. Two concave-convex kernels related by these envelopes
are lower and upper closed respectively and satisfy the corresponding
pointwise ordering.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

/-- The raw lower ball envelope in the second coordinate. -/
noncomputable def Bifunction.convexClosureInSecond {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u v => ERealFunction.ballInfEnvelope (K u) v

/-- The raw upper ball envelope in the first coordinate. -/
noncomputable def Bifunction.concaveClosureInFirst {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u v => ERealFunction.ballSupEnvelope (fun w => K w v) u

/-- The raw lower ball envelope in the first coordinate. -/
noncomputable def Bifunction.convexClosureInFirst {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u v => ERealFunction.ballInfEnvelope (fun w => K w v) u

/-- The raw upper ball envelope in the second coordinate. -/
noncomputable def Bifunction.concaveClosureInSecond {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u v => ERealFunction.ballSupEnvelope (K u) v

/-- Taking the raw concave closure twice in the first coordinate leaves it unchanged. -/
theorem Bifunction.concaveClosureInFirst_idempotent {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    Bifunction.concaveClosureInFirst (Bifunction.concaveClosureInFirst K) =
      Bifunction.concaveClosureInFirst K := by
  funext u v
  exact congrFun (ERealFunction.ballSupEnvelope_idempotent (fun w => K w v)) u

/-- Taking the raw convex closure twice in the second coordinate leaves it unchanged. -/
theorem Bifunction.convexClosureInSecond_idempotent {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    Bifunction.convexClosureInSecond (Bifunction.convexClosureInSecond K) =
      Bifunction.convexClosureInSecond K := by
  funext u v
  exact congrFun (ERealFunction.ballInfEnvelope_idempotent (K u)) v

/-- The canonical concave closure in the first coordinate is the negative convex closure
of the negated section, with the scalar convention for improper sections. -/
noncomputable def Bifunction.canonicalConcaveClosureInFirst {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u xStar => -convexFunctionClosure (fun u' => -K u' xStar) u

/-- The canonical scalar convex closure of each second-coordinate section. -/
noncomputable def Bifunction.canonicalConvexClosureInSecond {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u xStar => convexFunctionClosure (fun y => K u y) xStar

/-- The lower and upper closedness propositions assigned to a saddle kernel. -/
structure SaddleClosednessPredicates {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Type where
  lowerClosed : Prop
  upperClosed : Prop

/-- The two saddle closedness predicates defined by the appropriate ordered compositions
of raw convex and concave closures in each orientation. -/
def saddleClosednessPredicates : {m n : ℕ} →
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) → SaddleClosednessPredicates K :=
  fun {_ _} K =>
    {
      lowerClosed :=
        Bifunction.IsConcaveConvexOn Set.univ Set.univ K ∧
            Bifunction.convexClosureInSecond (Bifunction.concaveClosureInFirst K) = K ∨
          Bifunction.IsConvexConcaveOn Set.univ Set.univ K ∧
            Bifunction.convexClosureInFirst (Bifunction.concaveClosureInSecond K) = K,
      upperClosed :=
        Bifunction.IsConcaveConvexOn Set.univ Set.univ K ∧
            Bifunction.concaveClosureInFirst (Bifunction.convexClosureInSecond K) = K ∨
          Bifunction.IsConvexConcaveOn Set.univ Set.univ K ∧
            Bifunction.concaveClosureInSecond (Bifunction.convexClosureInFirst K) = K }

/-- A saddle kernel is lower closed when the lower closure composition for one of its
orientations fixes it. -/
@[reducible] def IsLowerClosedSaddleFunction : {m n : ℕ} →
    ((Fin m → ℝ) → (Fin n → ℝ) → EReal) → Prop :=
  fun {_ _} K => (saddleClosednessPredicates K).lowerClosed

/-- A saddle kernel is upper closed when the upper closure composition for one of its
orientations fixes it. -/
@[reducible] def IsUpperClosedSaddleFunction : {m n : ℕ} →
    ((Fin m → ℝ) → (Fin n → ℝ) → EReal) → Prop :=
  fun {_ _} K => (saddleClosednessPredicates K).upperClosed

/-- For concave-convex kernels paired by the two raw coordinate closures, the first is lower
closed, the second is upper closed, and the first lies below the second. -/
lemma Bifunction.closedness_and_order_of_rawClosurePair
    {m n : ℕ}
    {K1 K2 : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK1 : Bifunction.IsConcaveConvexOn Set.univ Set.univ K1)
    (hK2 : Bifunction.IsConcaveConvexOn Set.univ Set.univ K2)
    (hPair : K2 = Bifunction.concaveClosureInFirst K1 ∧ Bifunction.convexClosureInSecond K2 = K1) :
    IsLowerClosedSaddleFunction K1 ∧
      IsUpperClosedSaddleFunction K2 ∧
        ∀ (u : Fin m → ℝ) (xStar : Fin n → ℝ), K1 u xStar ≤ K2 u xStar := by
  obtain ⟨hFirst, hSecond⟩ := hPair
  refine ⟨Or.inl ⟨hK1, ?_⟩, Or.inl ⟨hK2, ?_⟩, ?_⟩
  · exact (congrArg Bifunction.convexClosureInSecond hFirst.symm).trans hSecond
  · exact (congrArg Bifunction.concaveClosureInFirst hSecond).trans hFirst.symm
  · intro u xStar
    rw [hFirst]
    exact ERealFunction.le_ballSupEnvelope (fun w => K1 w xStar) u

/-- If both orientation and fixed-point branches fail, the kernel is not upper closed. -/
lemma Bifunction.not_upperClosed_of_branch_obstructions
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hLeft :
      ¬ (Bifunction.IsConcaveConvexOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ)) K ∧
          Bifunction.concaveClosureInFirst (Bifunction.convexClosureInSecond K) = K))
    (hRight :
      ¬ (Bifunction.IsConvexConcaveOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ)) K ∧
          Bifunction.concaveClosureInSecond (Bifunction.convexClosureInFirst K) = K)) :
    ¬ IsUpperClosedSaddleFunction K := by
  intro hUpperClosed
  -- Step 1: unfold the disjunctive definition of upper closedness and discharge each branch
  -- with the corresponding obstruction hypothesis.
  rcases hUpperClosed with hUpperLeft | hUpperRight
  · exact hLeft hUpperLeft
  · exact hRight hUpperRight

namespace Bifunction

/-- Applying first-coordinate concave closure to the lower mixed closure gives the upper
mixed closure exactly when the lower mixed closure lies below the upper one. -/
theorem upperMixedClosure_eq_concaveClosure_iff {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    concaveClosureInFirst (convexClosureInSecond K) =
        concaveClosureInFirst (convexClosureInSecond (concaveClosureInFirst K)) ↔
      convexClosureInSecond (concaveClosureInFirst K) ≤
        concaveClosureInFirst (convexClosureInSecond K) := by
  have concave_mono : Monotone
      (concaveClosureInFirst (m := m) (n := n)) := by
    intro F G h u v
    exact iInf_mono fun _ ↦ iSup_mono fun w ↦ h w.1 v
  constructor
  · intro h
    rw [h]
    intro u v
    exact ERealFunction.le_ballSupEnvelope
      (fun w ↦ convexClosureInSecond (concaveClosureInFirst K) w v) u
  · intro h
    apply le_antisymm
    · apply concave_mono
      intro u v
      exact iSup_mono fun _ ↦ iInf_mono fun w ↦
        ERealFunction.le_ballSupEnvelope (fun z ↦ K z w.1) u
    · simpa only [concaveClosureInFirst_idempotent] using concave_mono h

/-- If second-coordinate convex closure recovers the lower mixed closure from the upper
one, then first-coordinate concave closure recovers the upper closure from the lower one. -/
theorem upperMixedClosure_eq_concaveClosure_of_recovery {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (h : convexClosureInSecond (concaveClosureInFirst (convexClosureInSecond K)) =
      convexClosureInSecond (concaveClosureInFirst K)) :
    concaveClosureInFirst (convexClosureInSecond K) =
      concaveClosureInFirst (convexClosureInSecond (concaveClosureInFirst K)) := by
  apply (upperMixedClosure_eq_concaveClosure_iff K).2
  rw [← h]
  intro u v
  exact ERealFunction.ballInfEnvelope_le (concaveClosureInFirst (convexClosureInSecond K) u) v

end Bifunction
