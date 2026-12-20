/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Fppf-local rings

`IsFppfLocalRing` requires a commutative ring `B` to be local and every faithfully flat,
finitely presented map `B → B'` to admit a ring retraction. Geometrically, this says
that every such affine cover of `Spec B` admits a section.
-/

@[expose] public section

universe u

/-- A commutative ring is fppf-local when it is local and every faithfully flat,
finitely presented extension admits a retraction. -/
def IsFppfLocalRing (B : Type u) [CommRing B] : Prop :=
  IsLocalRing B ∧
    (∀ (B' : Type u) [CommRing B'] (g : B →+* B'),
      g.FaithfullyFlat → g.FinitePresentation →
        ∃ r : B' →+* B, r.comp g = RingHom.id B)

end
