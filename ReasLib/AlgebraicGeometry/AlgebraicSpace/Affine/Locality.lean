/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Characterizations of affine morphisms of algebraic spaces

A morphism of algebraic spaces is affine iff it is representable and affine,
iff étale pullbacks from affine schemes are affine, iff some surjective étale
scheme atlas has affine projection, and iff some Zariski covering of the target
has affine inverse images.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Affine

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- `f` is relatively representable and satisfies the affine presheaf morphism
property induced by affine morphisms of schemes. -/
def representableAffine : Prop :=
  yoneda.relativelyRepresentable f ∧
    (over (@IsAffineHom : MorphismProperty Scheme.{u})).presheaf f

/-- `representableAffine f` means `f` is relatively representable and affine as a
presheaf morphism. -/
theorem representableAffine_iff : representableAffine f ↔
    yoneda.relativelyRepresentable f ∧
      (over (@IsAffineHom : MorphismProperty Scheme.{u})).presheaf f := Iff.rfl

namespace representableAffine

/-- Relative representability together with the affine presheaf
condition witnesses `representableAffine f`. -/
theorem of (hf : yoneda.relativelyRepresentable f)
    (h : (over (@IsAffineHom : MorphismProperty Scheme.{u})).presheaf f) :
    representableAffine f := ⟨hf, h⟩

/-- `representableAffine f` supplies relative representability and the
affine presheaf condition. -/
theorem spec (h : representableAffine f) :
    yoneda.relativelyRepresentable f ∧
      (over (@IsAffineHom : MorphismProperty Scheme.{u})).presheaf f := h

end representableAffine

/-- For every affine scheme `V` and étale morphism `V ⟶ Y`, the fibre product
`X ×_Y V` is an affine algebraic space. -/
def forallAffineEtale : Prop :=
  ∀ {V : Over S} [AlgebraicGeometry.IsAffine V.left] {P : AlgebraicSpace S}
    {g : ofOver V ⟶ Y} {pV : P ⟶ ofOver V} {pX : P ⟶ X},
    Etale g → IsPullback pV pX g f → IsAffine P

/-- `forallAffineEtale f` means every étale morphism from an affine scheme to `Y`
has affine fibre product with `X`. -/
theorem forallAffineEtale_iff : forallAffineEtale f ↔
    ∀ (V : Over S) [AlgebraicGeometry.IsAffine V.left] (P : AlgebraicSpace S)
      (g : ofOver V ⟶ Y) (pV : P ⟶ ofOver V) (pX : P ⟶ X),
      Etale g → IsPullback pV pX g f → IsAffine P := Iff.rfl

namespace forallAffineEtale

/-- A universal étale affine-scheme pullback condition witnesses
`forallAffineEtale f`. -/
theorem of (h : ∀ {V : Over S} [AlgebraicGeometry.IsAffine V.left]
    {P : AlgebraicSpace S} {g : ofOver V ⟶ Y} {pV : P ⟶ ofOver V} {pX : P ⟶ X},
    Etale g → IsPullback pV pX g f → IsAffine P) : forallAffineEtale f := h

/-- Under `forallAffineEtale f`, the vertex of any étale pullback of `f` from an
affine scheme is affine. -/
theorem spec (h : forallAffineEtale f) {V : Over S}
    [AlgebraicGeometry.IsAffine V.left] {P : AlgebraicSpace S}
    {g : ofOver V ⟶ Y} {pV : P ⟶ ofOver V} {pX : P ⟶ X} (hg : Etale g)
    (sq : IsPullback pV pX g f) : IsAffine P := h hg sq

end forallAffineEtale

namespace existsSurjectiveEtaleTarget

end existsSurjectiveEtaleTarget

/-- There exists a Zariski covering `Y = ⋃ Yᵢ` such that each inverse-image
morphism `f⁻¹(Yᵢ) ⟶ Yᵢ` is affine. -/
def existsZariskiCover : Prop :=
  ∃ (𝒰 : ZariskiCover.{u, u} Y),
    ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
      IsPullback pYi pX (𝒰.f i) f → Affine pYi

/-- `existsZariskiCover f` is the existence of a Zariski covering of `Y` whose
inverse images under `f` map affinely to the covering opens. -/
theorem existsZariskiCover_iff : existsZariskiCover f ↔
    ∃ (𝒰 : ZariskiCover.{u, u} Y),
      ∀ i (P : AlgebraicSpace S) (pYi : P ⟶ 𝒰.X i) (pX : P ⟶ X),
        IsPullback pYi pX (𝒰.f i) f → Affine pYi := Iff.rfl

namespace existsZariskiCover

/-- A Zariski covering of `Y` with affine inverse-image projections of `f`
witnesses `existsZariskiCover f`. -/
theorem of (𝒰 : ZariskiCover.{u, u} Y)
    (h : ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
      IsPullback pYi pX (𝒰.f i) f → Affine pYi) :
    existsZariskiCover f := ⟨𝒰, h⟩

/-- `existsZariskiCover f` supplies a Zariski covering of `Y` whose inverse
images under `f` map affinely to the covering opens. -/
theorem spec (h : existsZariskiCover f) :
    ∃ (𝒰 : ZariskiCover.{u, u} Y),
      ∀ i {P : AlgebraicSpace S} {pYi : P ⟶ 𝒰.X i} {pX : P ⟶ X},
        IsPullback pYi pX (𝒰.f i) f → Affine pYi := h

end existsZariskiCover

end Affine

end AlgebraicGeometry.AlgebraicSpace
