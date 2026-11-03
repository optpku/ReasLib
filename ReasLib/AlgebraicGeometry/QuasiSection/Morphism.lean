/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry

/-- A morphism `f : X ⟶ S` has a quasi-section if some finite surjective `π : S' ⟶ S`
makes the base change `pullback.snd f π` a split epimorphism. -/
def HasQuasiSection {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (S' : Scheme.{u}) (π : S' ⟶ S),
    IsFinite π ∧ Surjective π ∧ IsSplitEpi (pullback.snd f π)

end AlgebraicGeometry
