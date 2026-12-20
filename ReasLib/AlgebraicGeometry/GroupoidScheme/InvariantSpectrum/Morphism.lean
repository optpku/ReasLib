/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantBaseChange

/-!
# Invariant-ring maps of affine groupoid schemes

This module constructs the map on affine coordinate rings induced by a groupoid-scheme
morphism and restricts it to the equalizer subrings of invariant functions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

namespace Hom

/-- The map on affine object-coordinate rings induced by a groupoid-scheme morphism. -/
def objectRingMap {S : Scheme.{u}} {G G' : GroupoidScheme S} (F : Hom G' G)
    {A A' : Type u} [CommRing A] [CommRing A']
    (eU : Spec (CommRingCat.of A) ≅ G.U.left)
    (eU' : Spec (CommRingCat.of A') ≅ G'.U.left) : A →+* A' :=
  (Spec.preimage (eU'.hom ≫ F.obj.left ≫ eU.inv)).hom

/-- The map on affine arrow-coordinate rings induced by a groupoid-scheme morphism. -/
def arrowRingMap {S : Scheme.{u}} {G G' : GroupoidScheme S} (F : Hom G' G)
    {B B' : Type u} [CommRing B] [CommRing B']
    (eR : Spec (CommRingCat.of B) ≅ G.R.left)
    (eR' : Spec (CommRingCat.of B') ≅ G'.R.left) : B →+* B' :=
  (Spec.preimage (eR'.hom ≫ F.arrow.left ≫ eR.inv)).hom

end Hom

end AlgebraicGeometry.GroupoidScheme
