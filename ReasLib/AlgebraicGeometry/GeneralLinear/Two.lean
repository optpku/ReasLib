/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Data.Fin.Lift
public import ReasLib.AlgebraicGeometry.GeneralLinear.FirstRow
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.AffinePlane
import ReasLib.Tactic.StacksAttribute

/-!
# The general linear scheme of rank two

Coordinates are indexed by matrix positions, rather than an unrelated four-element type. The
first row gives explicit compatible morphisms to the affine plane, punctured affine plane, and
projective line.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

noncomputable section

universe u

namespace GLTwo

section CommRing

variable (k : Type u) [CommRing k]

add_to_stacks 01KX "rank-two matrix index" Fin.Lift

/-- The polynomial coordinate ring `k[a,b,c,d]`, indexed by positions of a `2 × 2` matrix. -/
@[stacks 01KX "rank-two polynomial coordinate ring"]
abbrev polynomialRing : Type u := GeneralLinear.polynomialRing k (Fin.Lift 2)

/-- The upper-left matrix coordinate `a`. -/
@[stacks 01KX "rank-two matrix coordinate a"]
abbrev a : polynomialRing k :=
  GeneralLinear.coordinate k (Fin.Lift 2) (ULift.up 0) (ULift.up 0)

/-- The upper-right matrix coordinate `b`. -/
@[stacks 01KX "rank-two matrix coordinate b"]
abbrev b : polynomialRing k :=
  GeneralLinear.coordinate k (Fin.Lift 2) (ULift.up 0) (ULift.up 1)

/-- The lower-left matrix coordinate `c`. -/
@[stacks 01KX "rank-two matrix coordinate c"]
abbrev c : polynomialRing k :=
  GeneralLinear.coordinate k (Fin.Lift 2) (ULift.up 1) (ULift.up 0)

/-- The lower-right matrix coordinate `d`. -/
@[stacks 01KX "rank-two matrix coordinate d"]
abbrev d : polynomialRing k :=
  GeneralLinear.coordinate k (Fin.Lift 2) (ULift.up 1) (ULift.up 1)

/-- The determinant `ad - bc` of the generic `2 × 2` matrix. -/
@[stacks 01KX "rank-two determinant"]
abbrev det : polynomialRing k := GeneralLinear.determinant k (Fin.Lift 2)

/-- The coordinate ring `k[a,b,c,d,1/(ad-bc)]` of `GL₂`. -/
@[stacks 01KX "rank-two general-linear coordinate ring"]
abbrev coordinateRing : Type u := GeneralLinear.coordinateRing k (Fin.Lift 2)

/-- The localized upper-left coordinate. -/
@[stacks 01KX "rank-two localized coordinate a"]
abbrev localizedA : coordinateRing k :=
  GeneralLinear.localizedCoordinate k (Fin.Lift 2) (ULift.up 0) (ULift.up 0)

/-- The localized upper-right coordinate. -/
@[stacks 01KX "rank-two localized coordinate b"]
abbrev localizedB : coordinateRing k :=
  GeneralLinear.localizedCoordinate k (Fin.Lift 2) (ULift.up 0) (ULift.up 1)

/-- The localized lower-left coordinate. -/
@[stacks 01KX "rank-two localized coordinate c"]
abbrev localizedC : coordinateRing k :=
  GeneralLinear.localizedCoordinate k (Fin.Lift 2) (ULift.up 1) (ULift.up 0)

/-- The localized lower-right coordinate. -/
@[stacks 01KX "rank-two localized coordinate d"]
abbrev localizedD : coordinateRing k :=
  GeneralLinear.localizedCoordinate k (Fin.Lift 2) (ULift.up 1) (ULift.up 1)

/-- The image of the generic determinant in the coordinate ring of `GL₂`. -/
@[stacks 01KX "rank-two localized determinant"]
abbrev localizedDeterminant : coordinateRing k :=
  algebraMap (polynomialRing k) (coordinateRing k) (det k)

/-- The `k`-algebra map `k[x,y] ⟶ k[a,b,c,d,1/(ad-bc)]` sending `x` to `a` and `y` to
`b`. -/
@[stacks 01KX "first-row coordinate comap"]
abbrev toAffinePlaneComap :
    PuncturedAffinePlane.coordinateRing k →ₐ[k] coordinateRing k :=
  GeneralLinear.FirstRow.coordinateComap k 1

/-- The rank-two general linear scheme `GL₂,k`. -/
@[stacks 01KX]
abbrev scheme : Scheme.{u} := GeneralLinear.scheme k (Fin.Lift 2)

/-- The canonical structure morphism from `GL₂,k` to `Spec(k)`. -/
@[stacks 01KX "rank-two general-linear structure morphism"]
abbrev toBase : scheme k ⟶ Spec (CommRingCat.of k) :=
  GeneralLinear.toBase k (Fin.Lift 2)

/-- The morphism from `GL₂,k` to canonical affine `2`-space induced by the first matrix row. -/
@[stacks 01KX "first-row morphism to affine two-space"]
abbrev toAffinePlane : scheme k ⟶ PuncturedAffinePlane.affinePlane k :=
  GeneralLinear.FirstRow.toAffineSpace k 1

end CommRing

end GLTwo
end
end AlgebraicGeometry

