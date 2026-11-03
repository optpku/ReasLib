/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe u v

namespace DividedPowers

/-- A divided power structure on `J ⊔ I.map f` is compatible with `gamma` and `delta` when
the induced maps from both divided power structures are divided-power morphisms. -/
def IsCompatible {A : Type u} [CommRing A] {I : Ideal A} (gamma : DividedPowers I)
    {B : Type v} [CommRing B] {J : Ideal B} (delta : DividedPowers J) (f : A →+* B) : Prop :=
  ∃ gammaBar : DividedPowers (J ⊔ I.map f),
    IsDPMorphism gamma gammaBar f ∧ IsDPMorphism delta gammaBar (RingHom.id B)

end DividedPowers
