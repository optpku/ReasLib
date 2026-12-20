/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import ReasLib.AlgebraicGeometry.GeneralLinear.GroupScheme
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.RingTheory.Algebra.FreeDimensional.UnitFixing

/-!
# The unit-fixing closed subgroup of GL_d over Spec(Z)

The closed subgroup G of GL_d cut out by g(e_1) = e_1, equivalently the equations
x_11 = 1 and x_i1 = 0 for i > 1, as a group algebraic space over Spec(Z).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GLFixOne

/-- The base scheme `Spec(Z)` in universe `u`. -/
abbrev specZ : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

/-- `specZ` is the spectrum of the universe-lifted integers. -/
theorem specZ_eq : specZ = Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  rfl

/-- The terminal algebraic space over `specZ`. -/
abbrev base : AlgebraicSpace specZ :=
  AlgebraicSpace.ofOver (Over.mk (𝟙 specZ))

/-- `base` is `specZ` viewed as an algebraic space over itself. -/
theorem base_eq : base = AlgebraicSpace.ofOver (Over.mk (𝟙 specZ)) :=
  rfl

/-- The ideal of matrix coordinates cutting out the first-column conditions
`x_11 = 1` and `x_i1 = 0` for `i ≠ 0`. -/
def fixOneIdeal (d : ℕ) [NeZero d] :
    Ideal (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d))) :=
  Ideal.span
    (Set.range fun i : Fin d ↦
      GeneralLinear.localizedCoordinate (ULift.{u} ℤ) (ULift.{u} (Fin d))
          (ULift.up i) (ULift.up 0) -
        algebraMap (ULift.{u} ℤ)
          (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))
          (if i = 0 then 1 else 0))

/-- The coordinate ring of the unit-fixing closed subscheme of `GL_d`. -/
abbrev coordinateRing (d : ℕ) [NeZero d] : Type u :=
  GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)) ⧸ fixOneIdeal d

/-- The structure map `Z → coordinateRing d`. -/
def algebraMapHom (d : ℕ) [NeZero d] :
    CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of (coordinateRing d) :=
  CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (coordinateRing d))

/-- The unit-fixing closed subscheme of `GL_d` over `specZ`. -/
def groupOver (d : ℕ) [NeZero d] : Over specZ :=
  Scheme.OverSpec.affine (algebraMapHom d)

/-- The underlying scheme of `groupOver d` is the spectrum of `coordinateRing d`. -/
theorem groupOver_left (d : ℕ) [NeZero d] :
    (groupOver d).left = Spec (CommRingCat.of (coordinateRing d)) :=
  rfl

/-- The closed immersion of coordinate rings from `GL_d` onto the unit-fixing locus. -/
def inclusionRingHom (d : ℕ) [NeZero d] :
    GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)) →+* coordinateRing d :=
  Ideal.Quotient.mk (fixOneIdeal d)

/-- The unit-fixing closed subgroup as an algebraic space over `specZ`. -/
def space (d : ℕ) [NeZero d] : AlgebraicSpace specZ :=
  AlgebraicSpace.ofOver (groupOver d)

/-- `space d` is `ofOver` of `groupOver d`. -/
theorem space_eq (d : ℕ) [NeZero d] : space d = AlgebraicSpace.ofOver (groupOver d) :=
  rfl

end AlgebraicGeometry.GLFixOne
