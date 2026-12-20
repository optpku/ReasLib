/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Units
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Étale neighborhoods for orders of vanishing on a curve

For a smooth curve over an algebraically closed field, this module defines the
canonical maps from the spectra of the residue fields at the generic point and
at closed points. An integral affine open in an object of the small étale site
is itself an étale object, with an inclusion into the original object. The
module also shows that every object of the site is locally Noetherian.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale.Small
open CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom]

/-- The canonical morphism from the generic point of a curve to its underlying scheme. -/
def genericPointInclusion :
    Spec (X.left.residueField (genericPoint X.left)) ⟶ X.left :=
  X.left.fromSpecResidueField (genericPoint X.left)

/-- The canonical morphism from the residue field of a closed point to the curve. -/
def closedPointInclusion (x : X.left) (hx : x ∈ closedPoints X.left) :
    Spec (X.left.residueField x) ⟶ X.left :=
  X.left.fromSpecResidueField x

/-- The type of closed points of the underlying scheme of `X`. -/
abbrev ClosedPoint := {x : X.left // x ∈ closedPoints X.left}

namespace EtaleOrders

/-- An integral affine open of an étale object over `X`. -/
abbrev IntegralAffineOpen (U : X.left.Etale) :=
  {V : U.left.affineOpens // IsIntegral (V : Scheme)}

/-- The integrality property stored by an integral affine open. -/
instance IntegralAffineOpen.isIntegral (U : X.left.Etale)
    (V : IntegralAffineOpen X U) : IsIntegral (V.1 : Scheme) := V.2

/-- The affine-open property stored by an integral affine open. -/
instance IntegralAffineOpen.isAffine (U : X.left.Etale)
    (V : IntegralAffineOpen X U) : IsAffine (V.1 : Scheme) := inferInstance

/-- The étale object represented by an integral affine open subscheme. -/
noncomputable def IntegralAffineOpen.toEtale (U : X.left.Etale)
    (V : IntegralAffineOpen X U) : X.left.Etale :=
  Scheme.Etale.mk ((V.1 : U.left.Opens).ι ≫ U.hom)

/-- The inclusion of an integral affine open into its ambient étale object. -/
noncomputable def IntegralAffineOpen.inclusion (U : X.left.Etale)
    (V : IntegralAffineOpen X U) : V.toEtale ⟶ U :=
  MorphismProperty.Over.homMk ((V.1 : U.left.Opens).ι) (by
    dsimp [IntegralAffineOpen.toEtale]
    rfl)

/-- The open subscheme attached to an integral affine open is integral. -/
instance IntegralAffineOpen.toEtale_isIntegral (U : X.left.Etale)
    (V : IntegralAffineOpen X U) : IsIntegral V.toEtale.left := by
  change IsIntegral (V.1 : Scheme)
  exact V.2

/-- The open subscheme attached to an integral affine open is affine. -/
instance IntegralAffineOpen.toEtale_isAffine (U : X.left.Etale)
    (V : IntegralAffineOpen X U) : IsAffine V.toEtale.left := by
  change IsAffine (V.1 : Scheme)
  infer_instance

/-- Every étale object over the smooth curve is locally Noetherian. -/
theorem isLocallyNoetherian (U : X.left.Etale) : IsLocallyNoetherian U.left := by
  exact @LocallyOfFiniteType.isLocallyNoetherian U.left X.left U.hom inferInstance
    (LocallyOfFiniteType.isLocallyNoetherian X.hom)

variable (U : X.left.Etale) [IsIntegral U.left]

end EtaleOrders

end AlgebraicGeometry.SchemeOverField
