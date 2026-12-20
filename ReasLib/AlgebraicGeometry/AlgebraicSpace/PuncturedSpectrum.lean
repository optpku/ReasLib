/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.Defs
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# The punctured spectrum as an algebraic space

For a local ring `A`, the scheme `Spec(A)` and its open complement
`U = Spec(A) \ {𝔪}` are algebraic spaces over `Spec(A)`, and the open
immersion `U ⟶ Spec(A)` is the Yoneda image of the scheme-level open
immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme `Spec(A)` as an algebraic space over itself. -/
def specSpace (A : Type u) [CommRing A] : AlgebraicSpace (Spec (CommRingCat.of A)) :=
  ofOver (Over.mk (𝟙 (Spec (CommRingCat.of A))))

/-- The punctured spectrum `U = Spec(A) \ {𝔪}` as an algebraic space over
`Spec(A)`. -/
def puncturedSpace (A : Type u) [CommRing A] [IsLocalRing A] :
    AlgebraicSpace (Spec (CommRingCat.of A)) :=
  ofOver (Over.mk (PuncturedSpectrum.puncturedOpen A).ι)

/-- The open immersion `U ⟶ Spec(A)` of algebraic spaces over `Spec(A)`. -/
def puncturedι (A : Type u) [CommRing A] [IsLocalRing A] :
    puncturedSpace A ⟶ specSpace A :=
  ofOverMap
    (Over.homMk (PuncturedSpectrum.puncturedOpen A).ι
      (Category.comp_id (PuncturedSpectrum.puncturedOpen A).ι))

end AlgebraicGeometry.AlgebraicSpace
