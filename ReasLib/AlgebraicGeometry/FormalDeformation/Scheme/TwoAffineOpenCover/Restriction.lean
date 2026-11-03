/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Affine.Spec
public import ReasLib.AlgebraicGeometry.FormalDeformation.Restriction
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.TwoAffineOpenCover

/-!
# Restriction of algebra deformations along a two-chart affine overlap

Each leg of the restriction cospan takes spectrum, restricts to the corresponding
infinitesimal overlap open, and takes its global sections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {X : Scheme.{u}}

/-- The open of `Spec Γ(X, U₁)` corresponding to `U₁ ⊓ U₂`. -/
abbrev overlapOpenSpec₁ (c : TwoAffineOpenCover X) : (Spec Γ(X, c.U₁)).Opens :=
  c.fromSpec₁ ⁻¹ᵁ (c.U₁ ⊓ c.U₂)

/-- The open of `Spec Γ(X, U₂)` corresponding to `U₁ ⊓ U₂`. -/
abbrev overlapOpenSpec₂ (c : TwoAffineOpenCover X) : (Spec Γ(X, c.U₂)).Opens :=
  c.fromSpec₂ ⁻¹ᵁ (c.U₁ ⊓ c.U₂)

/-- `fromSpec₁` is an open immersion. -/
theorem isOpenImmersion_fromSpec₁ (c : TwoAffineOpenCover X) :
    IsOpenImmersion c.fromSpec₁ :=
  inferInstanceAs (IsOpenImmersion c.isAffine_U₁.fromSpec)

/-- `fromSpec₂` is an open immersion. -/
theorem isOpenImmersion_fromSpec₂ (c : TwoAffineOpenCover X) :
    IsOpenImmersion c.fromSpec₂ :=
  inferInstanceAs (IsOpenImmersion c.isAffine_U₂.fromSpec)

/-- The composite open immersion of the first overlap open into `X`. -/
theorem isOpenImmersion_overlapOpenSpec₁_ι_fromSpec (c : TwoAffineOpenCover X) :
    IsOpenImmersion ((overlapOpenSpec₁ c).ι ≫ c.fromSpec₁) :=
  @IsOpenImmersion.comp _ _ _ (overlapOpenSpec₁ c).ι c.fromSpec₁
    inferInstance (isOpenImmersion_fromSpec₁ c)

/-- The composite open immersion of the second overlap open into `X`. -/
theorem isOpenImmersion_overlapOpenSpec₂_ι_fromSpec (c : TwoAffineOpenCover X) :
    IsOpenImmersion ((overlapOpenSpec₂ c).ι ≫ c.fromSpec₂) :=
  @IsOpenImmersion.comp _ _ _ (overlapOpenSpec₂ c).ι c.fromSpec₂
    inferInstance (isOpenImmersion_fromSpec₂ c)

/-- The overlap open of `Spec Γ(X, U₁)` is isomorphic to `U₁ ⊓ U₂` over `X`. -/
def overlapIso₁ (c : TwoAffineOpenCover X) :
    (overlapOpenSpec₁ c).toScheme ≅ (c.U₁ ⊓ c.U₂).toScheme :=
  @IsOpenImmersion.isoOfRangeEq _ _ _
    ((overlapOpenSpec₁ c).ι ≫ c.fromSpec₁) (c.U₁ ⊓ c.U₂).ι
    (isOpenImmersion_overlapOpenSpec₁_ι_fromSpec c) inferInstance <| by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    exact congr_arg (SetLike.coe : X.Opens → Set X)
      ((c.isAffine_U₁.fromSpec.image_preimage_eq_opensRange_inf (c.U₁ ⊓ c.U₂)).trans
        (by simp [IsAffineOpen.opensRange_fromSpec]))

/-- The overlap open of `Spec Γ(X, U₂)` is isomorphic to `U₁ ⊓ U₂` over `X`. -/
def overlapIso₂ (c : TwoAffineOpenCover X) :
    (overlapOpenSpec₂ c).toScheme ≅ (c.U₁ ⊓ c.U₂).toScheme :=
  @IsOpenImmersion.isoOfRangeEq _ _ _
    ((overlapOpenSpec₂ c).ι ≫ c.fromSpec₂) (c.U₁ ⊓ c.U₂).ι
    (isOpenImmersion_overlapOpenSpec₂_ι_fromSpec c) inferInstance <| by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    exact congr_arg (SetLike.coe : X.Opens → Set X)
      ((c.isAffine_U₂.fromSpec.image_preimage_eq_opensRange_inf (c.U₁ ⊓ c.U₂)).trans
        (by simp [IsAffineOpen.opensRange_fromSpec]))

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (c : TwoAffineOpenCover X)
variable (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))

/-- The structure morphism of `Spec P₁` over `k`. -/
def specStructureHom₁ :
    Spec (CommRingCat.of (hX.sectionsAlgOverSpec c.U₁)) ⟶
      Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier) :=
  let P : CommAlgCat k := hX.sectionsAlgOverSpec c.U₁
  FlatSchemeCat.specStructureHom Λ k P

/-- The structure morphism of `Spec P₂` over `k`. -/
def specStructureHom₂ :
    Spec (CommRingCat.of (hX.sectionsAlgOverSpec c.U₂)) ⟶
      Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier) :=
  let P : CommAlgCat k := hX.sectionsAlgOverSpec c.U₂
  FlatSchemeCat.specStructureHom Λ k P

/-- The residue object `(k, P₁₂)`. -/
abbrev ofResidue_ringInf : FlatAlgebraCat Λ k :=
  let P : CommAlgCat k := hX.sectionsAlgOverSpec (c.U₁ ⊓ c.U₂)
  FlatAlgebraCat.ofResidue Λ k P

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
