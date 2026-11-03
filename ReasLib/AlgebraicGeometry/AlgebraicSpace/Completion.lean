/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.Scheme.RepresentableProperty
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.Subsheaf

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Completion

variable {S : Scheme.{u}} {X Z : (Over S)ᵒᵖ ⥤ Type u}

/-- A section belongs to the nth infinitesimal neighbourhood when its
pullback of the subspace is a closed immersion with kernel power `n + 1` zero. -/
def inStage (inclusion : Z ⟶ X) (n : ℕ) {U : Over S} (element : X.obj (op U)) : Prop :=
  ∃ (V : Over S) (projection : V ⟶ U) (morphism : yoneda.obj V ⟶ Z),
    IsPullback morphism (yoneda.map projection) inclusion (yonedaEquiv.symm element) ∧
      IsClosedImmersion projection.left ∧ projection.left.ker ^ (n + 1) = ⊥

end AlgebraicGeometry.AlgebraicSpace.Completion
