/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.RingTheory.Henselian.Henselization

/-!
# The spectrum of a henselized stalk

For a point `s` of a scheme `S`, a chosen henselization of the local ring
at `s` gives a canonical morphism from its spectrum to `S`.
`Scheme.Henselization.map` composes the spectrum map induced by the
henselization algebra map with the canonical morphism from the stalk
spectrum to `S`.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Henselization

/-- The canonical morphism from the spectrum of a chosen henselization of the stalk at
`s` to `S`. -/
noncomputable def map.{u} (S : Scheme.{u}) (s : S) (Rh : Type u) [CommRing Rh]
    [Algebra (S.presheaf.stalk s) Rh] [IsHenselizationOf (S.presheaf.stalk s) Rh] :
    Spec (CommRingCat.of Rh) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s) Rh)) ≫
    S.fromSpecStalk s

end AlgebraicGeometry.Scheme.Henselization
