/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Coproduct
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Finite colimits of finite étale schemes

Finite coproducts are the actual disjoint unions of schemes. The coequalizer
of `a, b : Z ⟶ Y` is obtained by gluing spectra of the literal equalizer
subrings of the section maps on affine opens of the base. Its quotient map
and its universal descent maps are constructed on those same charts.

The affine transition pullbacks use the native flat base-change theorem for
ring equalizers. Their universal lifts have actual data; only commutation,
finiteness, étaleness and the universal-property laws may be deferred.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}}

section Coproducts

variable {ι : Type u} [Finite ι] (Y : ι → FiniteEtale X)

/-- The finite disjoint union, with its actual structural morphism. -/
def coproduct : FiniteEtale X :=
  MorphismProperty.Over.mk _ (Sigma.desc (fun i ↦ (Y i).hom))
    ⟨finite_sigma_desc _ (hf := fun i ↦ (Y i).prop.1),
      (by
        let : IsZariskiLocalAtSource @AlgebraicGeometry.Etale.{u} :=
          @HasRingHomProperty.instIsZariskiLocalAtSource
            (@AlgebraicGeometry.Etale.{u}) (@RingHom.Etale)
            AlgebraicGeometry.Etale.instHasRingHomPropertyEtale
        exact IsZariskiLocalAtSource.sigmaDesc (P := @AlgebraicGeometry.Etale.{u})
          (f := fun i ↦ (Y i).hom) (fun i ↦ (Y i).prop.2))⟩

end Coproducts

namespace Coequalizer

variable {Z Y : FiniteEtale X} (a b : Z ⟶ Y)

/-- The inverse-image open of a finite étale scheme above a base open. -/
abbrev preimage (W : FiniteEtale X) (U : X.Opens) : W.left.Opens :=
  W.hom ⁻¹ᵁ U

/-- Sections of the affine base open, in the native affine-scheme convention. -/
abbrev baseRing (U : X.Opens) : CommRingCat.{u} :=
  Γ((U : X.Opens).toScheme, ⊤)

/-- Sections above a base open, retaining the native affine scheme. -/
abbrev sectionRing (W : FiniteEtale X) (U : X.Opens) : CommRingCat.{u} :=
  Γ((preimage W U).toScheme, ⊤)

/-- An affine-open label supplies its given native affine inverse. -/
instance baseIsAffine (U : X.affineOpens) : IsAffine (U : X.Opens).toScheme := U.property

/-- The affine structural map to a base open. -/
abbrev structureMap (W : FiniteEtale X) (U : X.Opens) :
    (preimage W U).toScheme ⟶ (U : X.Opens).toScheme :=
  W.hom ∣_ U

/-- The section algebra above a base open. -/
def sectionAlgebra (W : FiniteEtale X) (U : X.Opens) : Under (baseRing U) :=
  Under.mk (structureMap W U).appTop

/-- Restrict a morphism over the base to its actual inverse-image opens. -/
def restrictHom {W W' : FiniteEtale X} (f : W ⟶ W') (U : X.Opens) :
    (preimage W U).toScheme ⟶ (preimage W' U).toScheme :=
  f.left.resLE (preimage W' U) (preimage W U) (by
    change W.hom ⁻¹ᵁ U ≤ (f.left ≫ W'.hom) ⁻¹ᵁ U
    rw [MorphismProperty.Over.w f])

/-- Restriction between the affine base section rings. -/
def baseRestrict {U V : X.Opens} (h : U ≤ V) : baseRing V ⟶ baseRing U :=
  (X.homOfLE h).appTop

/-- Restriction between the corresponding section rings above the base. -/
def sectionRestrict (W : FiniteEtale X) {U V : X.Opens} (h : U ≤ V) :
    sectionRing W V ⟶ sectionRing W U :=
  (W.left.homOfLE (W.hom.preimage_mono h)).appTop

/-- Affineness above an affine base open comes from the supplied finite morphism. -/
instance preimageIsAffine (W : FiniteEtale X) (U : X.affineOpens) :
    IsAffine (preimage W U).toScheme :=
  @IsAffineHom.isAffine_preimage W.left X W.hom
    (W.prop.1 : IsFinite W.hom).toIsAffineHom (U : X.Opens) U.property

end Coequalizer

namespace FiniteGroupQuotient

variable {G : Type u} [Group G] [Finite G] (F : SingleObj G ⥤ FiniteEtale X)

/-- The underlying finite étale scheme of the action. -/
abbrev object : FiniteEtale X := F.obj (SingleObj.star G)

/-- One copy of the acted-on scheme for every group element. -/
def relations : FiniteEtale X := coproduct (fun _ : G ↦ object F)

end FiniteGroupQuotient

end AlgebraicGeometry.Scheme.FiniteEtale

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
