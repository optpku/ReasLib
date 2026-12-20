/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.BaseChange
public import ReasLib.AlgebraicGeometry.GroupoidScheme.ChangeAmbient

/-!
# Base change from the invariant spectrum of an affine groupoid scheme

This module constructs the invariant-spectrum presentation of an affine groupoid and its
base change along an explicit map from the invariant equalizer ring.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The map from the affine object scheme to the spectrum of its invariant equalizer. -/
def invariantSpectrumMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (target : A →+* B)
    (eU : Spec (CommRingCat.of A) ≅ G.U.left) :
    G.U.left ⟶ Spec (CommRingCat.of (target.eqLocus (algebraMap A B))) :=
  eU.inv ≫ Spec.map (CommRingCat.ofHom (target.eqLocus (algebraMap A B)).subtype)

end AlgebraicGeometry.GroupoidScheme
