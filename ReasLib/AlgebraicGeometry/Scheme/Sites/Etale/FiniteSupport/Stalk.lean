/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ResidueField
public import Mathlib.FieldTheory.Minpoly.Field
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct

/-!
# Stalk comparison for the compact-support presheaf

The canonical maps identifying the presheaf fibre of `f_{p!} F` at a geometric
point `ȳ` with the coproduct of the sheaf fibres of `F` at geometric points of
`X` over `ȳ`.
-/

@[expose] public section

open CategoryTheory hiding Over
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [fQuasiFinite : LocallyQuasiFinite f]
  [fLocallyFiniteType : LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

/-- The pairing lift of a geometric point of `X` over `ȳ` with a lift of `ȳ` to
an étale `Y`-scheme, as a morphism to `X_V`. -/
private def pairingSchemeHom {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (x : Fiber f ybar) :
    Spec (.of ybar.K) ⟶ baseChangeScheme f V :=
  pullback.lift v.left x.lift ((CategoryTheory.Over.w v).trans x.fac.symm)

/-- The pairing lift of a geometric point of `X` over `ȳ` with a lift of `ȳ` to
an étale `Y`-scheme, as a point of `X_V`. -/
private def pairingPoint {V : Y.Etale} (v : (toSmallEtalePoint ybar).fiber.obj V)
    (x : Fiber f ybar) : baseChangeScheme f V :=
  pairingSchemeHom f ybar v x (default : Spec (.of ybar.K))

/-- The point recorded by `SpecToEquivOfField` is the image of the unique point
of `Spec K`. -/
private theorem specToEquivOfField_fst_eq_apply {K : Type u} [Field K] {S : Scheme.{u}}
    (g : Spec (.of K) ⟶ S) :
    (SpecToEquivOfField K S g).1 = g default :=
  (Eq.trans
      (Scheme.fromSpecResidueField_apply (SpecToEquivOfField K S g).1
        (Spec.map (SpecToEquivOfField K S g).2 default)).symm
      (Scheme.Hom.comp_apply (Spec.map (SpecToEquivOfField K S g).2)
        (S.fromSpecResidueField (SpecToEquivOfField K S g).1) default).symm).trans
    (congrArg (fun h : Spec (.of K) ⟶ S ↦ h default)
      ((SpecToEquivOfField K S).left_inv g))

include fQuasiFinite fLocallyFiniteType

-- Restriction domains agree by unfolding the private open-shrinking definitions.

end AlgebraicGeometry.Scheme.Etale

end
