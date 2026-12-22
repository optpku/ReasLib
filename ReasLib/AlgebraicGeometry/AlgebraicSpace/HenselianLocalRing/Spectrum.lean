/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Stalk.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage

/-!
# Henselization of a decent algebraic space at a point

A Type-u henselization of the stalk at an affine elementary étale neighbourhood
realizes `Spec(𝒪_{X,x}^h)` as an algebraic space over `S`, together with the
open complement of a closed point and the punctured henselization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Henselization

/-- The structural morphism obtained from a henselization of a stalk of a represented
étale neighbourhood, followed by its map to the ambient algebraic space. -/
def fromNeighborhood {S : Scheme.{u}} {X : AlgebraicSpace S}
    (T : Over S) (a : ofOver T ⟶ X) (p : T.left) (R : Type u)
    [CommRing R] [Algebra (T.left.presheaf.stalk p) R]
    [IsHenselizationOf (T.left.presheaf.stalk p) R] :
    ofOver (Over.mk (Scheme.Henselization.map T.left p R ≫ T.hom)) ⟶ X :=
  ofOverMap (Over.homMk (Scheme.Henselization.map T.left p R)) ≫ a

/-- The inclusion of the punctured spectrum, with its structure map to the base explicit. -/
def puncturedι {S : Scheme.{u}} (R : Type u) [CommRing R] [IsLocalRing R]
    (a : Spec (CommRingCat.of R) ⟶ S) :
    ofOver (Over.mk ((PuncturedSpectrum.puncturedOpen R).ι ≫ a)) ⟶
      ofOver (Over.mk a) :=
  ofOverMap (Over.homMk (PuncturedSpectrum.puncturedOpen R).ι)

end Henselization

end AlgebraicGeometry.AlgebraicSpace
