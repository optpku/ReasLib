/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Finite.Basic
public import ReasLib.Algebra.IndEtaleEnvelope.Presentation
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex

/-!
# The ind-étale envelope `T(A)`

`T(A)` is the directed colimit of the finite-stage tensors `B_E` of
faithfully flat standard-smooth presentations of relative dimension 0.
A ring map `φ : A →+* A'` acts by coefficient pushforward on presentations,
sends finite stages `B_E` to `B_{φ(E)}`, and induces `T(A) →+* T(A')` by
the colimit comparison associated to the resulting natural transformation.
-/

@[expose] public section

universe u

open Algebra CategoryTheory Limits CommRingCat MvPolynomial
open Algebra.IndEtaleEnvelope

namespace Algebra.IndEtaleEnvelope

variable {A : Type u} [CommRing A]

/-- The directed index poset `I(A)` of finite subsets of `S(A)`. -/
abbrev Index (A : Type u) [CommRing A] :=
  { E : Set (Presentation A) // E.Finite }

/-- The empty finite subset of `S(A)`, indexing the initial stage `B_∅`. -/
def emptyIndex (A : Type u) [CommRing A] : Index A :=
  ⟨∅, Set.finite_empty⟩

/-- Variables of the finite-stage algebra `B_E`, as a disjoint union of the
variable sets of the presentations in `E`. -/
abbrev StageVars (E : Index A) : Type u :=
  (p : E.1) × Fin p.1.n

/-- Rename a relation of a presentation in `E` into the disjoint-union
polynomial ring of the stage. -/
noncomputable def stageRelation (E : Index A) (x : StageVars E) :
    MvPolynomial (StageVars E) A :=
  rename (fun j : Fin x.1.1.n ↦ (⟨x.1, j⟩ : StageVars E)) (x.1.1.relations x.2)

/-- The relation ideal of the finite-stage algebra `B_E`. -/
noncomputable def stageIdeal (E : Index A) : Ideal (MvPolynomial (StageVars E) A) :=
  Ideal.span (Set.range (stageRelation E))

/-- The finite-stage algebra `B_E`, realized as a disjoint-union polynomial
quotient. For `E = {A → B₁, …, A → Bₙ}` this is the tensor product
`B₁ ⊗[A] ⋯ ⊗[A] Bₙ`. -/
abbrev stage (E : Index A) : Type u :=
  MvPolynomial (StageVars E) A ⧸ stageIdeal E

/-- Variable renaming along an inclusion `E ⊆ E'` of finite subsets of
`S(A)`. -/
def stageVarsMap {E E' : Index A} (h : E ≤ E') : StageVars E → StageVars E' :=
  fun x ↦ ⟨⟨x.1.1, h x.1.2⟩, x.2⟩

/-- The empty stage has no variables. -/
instance instIsEmptyStageVarsEmpty (A : Type u) [CommRing A] :
    IsEmpty (StageVars (emptyIndex A)) :=
  ⟨fun x ↦ x.1.2⟩

/-- Comparison of the empty-stage algebra with `A`. -/
noncomputable def stageEmptyEquiv (A : Type u) [CommRing A] :
    stage (emptyIndex A) ≃+* A :=
  (Ideal.quotEquivOfEq
      ((congrArg Ideal.span (Set.range_eq_empty (stageRelation (emptyIndex A)))).trans
        Ideal.span_empty)).trans
    ((RingEquiv.quotientBot _).trans (isEmptyAlgEquiv A _).toRingEquiv)

end Algebra.IndEtaleEnvelope

open Algebra.IndEtaleEnvelope

namespace Algebra.IndEtaleEnvelope

variable {A : Type u} [CommRing A]

end Algebra.IndEtaleEnvelope
