/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Invariance under parallel morphisms

Invariance is expressed by forward factorization, a commuting isomorphism of pullbacks,
or equality of pulled-back subobjects.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {R U T : C}

namespace Morphism

/-- An arrow is forward invariant under `s` and `t` when the target map restricted to
its pullback along `s` factors through that arrow. -/
def IsForwardInvariant (s t : R ⟶ U) (i : T ⟶ U) : Prop :=
  ∃ h : pullback i s ⟶ T, h ≫ i = pullback.snd i s ≫ t

/-- An arrow is pullback invariant under `s` and `t` when its two pullbacks are
isomorphic by an isomorphism commuting with the projections to the relation object. -/
def IsPullbackInvariant (s t : R ⟶ U) (i : T ⟶ U) : Prop :=
  ∃ e : pullback i t ≅ pullback i s,
    e.hom ≫ pullback.snd i s = pullback.snd i t

end Morphism

namespace Subobject

/-- A subobject is invariant under parallel arrows when its pullbacks along the
target and source arrows are equal. -/
def IsInvariant (s t : R ⟶ U) (Q : Subobject U) : Prop :=
  (Subobject.pullback t).obj Q = (Subobject.pullback s).obj Q

end Subobject
end CategoryTheory
