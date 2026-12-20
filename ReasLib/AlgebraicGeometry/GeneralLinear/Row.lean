/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.GeneralLinear.Scheme
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.Projectivization

/-!
# Rows of the universal general linear matrix

A chosen row of the universal invertible matrix gives a canonical morphism to punctured affine
space and, in finite rank, to projective space. Predicates characterize these maps independently
of their constructors.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GeneralLinear.Row

variable (R : Type u) [CommRing R] (ι : Type u) [Fintype ι] [DecidableEq ι]

/-- The comorphism sending affine coordinates to row `i` of the universal matrix. -/
@[stacks 01KX "universal general-linear row comorphism"]
noncomputable abbrev coordinateComap (i : ι) :
    PuncturedAffineSpace.coordinateRing ι R →ₐ[R] GeneralLinear.coordinateRing R ι :=
  MvPolynomial.aeval (fun j ↦ GeneralLinear.localizedCoordinate R ι i j)

/-- The morphism from the general linear scheme to affine space induced by row `i`. -/
@[stacks 01KX "universal general-linear row morphism"]
noncomputable abbrev toAffineSpace (i : ι) :
  GeneralLinear.scheme R ι ⟶ PuncturedAffineSpace.affineSpace ι R :=
  Spec.map (CommRingCat.ofHom (coordinateComap R ι i).toRingHom) ≫
    (PuncturedAffineSpace.coordinateModelIso ι R).inv

/-- A morphism to punctured affine space realizes row `i` when composing with the open inclusion
recovers the explicit row morphism to affine space. -/
@[stacks 01KX "row morphism to punctured affine space"]
def IsPuncturedLift
    {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : GeneralLinear.scheme R ι ⟶
      (PuncturedAffineSpace.puncturedOpen ι R).toScheme) : Prop :=
  f ≫ (PuncturedAffineSpace.puncturedOpen ι R).ι = toAffineSpace R ι i

section ProjectiveSpace

variable (n : ℕ)

end ProjectiveSpace

end AlgebraicGeometry.GeneralLinear.Row
