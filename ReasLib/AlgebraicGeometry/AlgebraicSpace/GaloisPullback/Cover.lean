/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.ConstantGroup
public import ReasLib.NumberTheory.AlgebraicNumbers
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Spectrum

/-!
# Galois pullback cover over `Spec AlgebraicNumbers.algebraicQ`

This module records the scheme
`U = Spec AlgebraicNumbers.algebraicQ ×_{Spec ℚ} Spec AlgebraicNumbers.algebraicQ` over `Spec AlgebraicNumbers.algebraicQ`, the
diagonal section, the discrete Galois action on the first factor, and the
constant group scheme of `Gal(AlgebraicNumbers.algebraicQ / ℚ)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme.PreRelation

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.GaloisPullback

/-- The base scheme `S = Spec AlgebraicNumbers.algebraicQ`. -/
abbrev base : Scheme.{0} := Spec (CommRingCat.of AlgebraicNumbers.algebraicQ)

/-- The base scheme is the spectrum of `AlgebraicNumbers.algebraicQ`. -/
theorem base_eq : base = Spec (CommRingCat.of AlgebraicNumbers.algebraicQ) := rfl

/-- The structure morphism `Spec AlgebraicNumbers.algebraicQ ⟶ Spec ℚ`. -/
abbrev specMapQ : Spec (CommRingCat.of AlgebraicNumbers.algebraicQ) ⟶ Spec (CommRingCat.of ℚ) :=
  FieldExtension.specMap ℚ AlgebraicNumbers.algebraicQ

/-- `specMapQ` is the canonical morphism induced by `ℚ ⟶ AlgebraicNumbers.algebraicQ`. -/
theorem specMapQ_eq : specMapQ = FieldExtension.specMap ℚ AlgebraicNumbers.algebraicQ := rfl

/-- The cover `U = Spec AlgebraicNumbers.algebraicQ ×_{Spec ℚ} Spec AlgebraicNumbers.algebraicQ` as a scheme over
`Spec AlgebraicNumbers.algebraicQ`, via the second projection. -/
def cover : Over base :=
  Over.mk (pullback.snd specMapQ specMapQ)

/-- The underlying scheme of the cover is the fibre product of two copies of
`Spec AlgebraicNumbers.algebraicQ` over `Spec ℚ`. -/
theorem cover_left :
    cover.left = pullback specMapQ specMapQ := rfl

/-- The structure morphism of the cover is the second projection of the fibre
product. -/
theorem cover_hom : cover.hom = pullback.snd specMapQ specMapQ := rfl

/-- The diagonal section `Spec AlgebraicNumbers.algebraicQ ⟶ U` as a morphism of schemes. -/
def sectionLeft : base ⟶ cover.left :=
  pullback.lift (𝟙 base) (𝟙 base) rfl

/-- `sectionLeft` is the pullback lift of the pair of identities. -/
theorem sectionLeft_eq :
    sectionLeft = pullback.lift (𝟙 base) (𝟙 base) rfl := rfl

/-- The diagonal section lies over `Spec AlgebraicNumbers.algebraicQ`. -/
theorem sectionHom_w : sectionLeft ≫ cover.hom = 𝟙 base := by
  exact pullback.lift_snd _ _ _

/-- The diagonal section `Spec AlgebraicNumbers.algebraicQ ⟶ U` as a morphism over
`Spec AlgebraicNumbers.algebraicQ`. -/
def sectionHom : Over.mk (𝟙 base) ⟶ cover :=
  Over.homMk sectionLeft sectionHom_w

/-- The underlying scheme morphism of `sectionHom` is `sectionLeft`. -/
theorem sectionHom_left : sectionHom.left = sectionLeft := rfl

/-- First-factor Galois action on `U` commutes with the left projection to
`Spec ℚ`. -/
theorem actionLeft_eq₁ (σ : AlgebraicNumbers.gal) :
    specMapQ ≫ 𝟙 (Spec (CommRingCat.of ℚ)) = (FieldExtension.Galois.specAut σ).asIso.hom ≫ specMapQ := by
  simpa only [specMapQ, FieldExtension.Galois.specAut_hom, Category.comp_id] using
    (FieldExtension.Galois.baseAut_over ℚ AlgebraicNumbers.algebraicQ σ⁻¹).symm

/-- The underlying scheme morphism of the Galois action of `σ` on `U`. -/
def actionLeft (σ : AlgebraicNumbers.gal) : cover.left ⟶ cover.left :=
  pullback.map specMapQ specMapQ specMapQ specMapQ
    (FieldExtension.Galois.specAut σ).asIso.hom (𝟙 base) (𝟙 (Spec (CommRingCat.of ℚ)))
    (actionLeft_eq₁ σ) rfl

/-- `actionLeft σ` is `pullback.map` of `FieldExtension.Galois.specAut σ` on the first factor and
the identity on the second factor. -/
theorem actionLeft_eq (σ : AlgebraicNumbers.gal) :
    actionLeft σ =
      pullback.map specMapQ specMapQ specMapQ specMapQ
        (FieldExtension.Galois.specAut σ).asIso.hom (𝟙 base) (𝟙 (Spec (CommRingCat.of ℚ)))
        (actionLeft_eq₁ σ) rfl := rfl

/-- The Galois action on `U` lies over `Spec AlgebraicNumbers.algebraicQ`. -/
theorem actionLeft_w (σ : AlgebraicNumbers.gal) : actionLeft σ ≫ cover.hom = cover.hom := by
  change actionLeft σ ≫ pullback.snd specMapQ specMapQ =
    pullback.snd specMapQ specMapQ
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end AlgebraicGeometry.AlgebraicSpace.GaloisPullback
