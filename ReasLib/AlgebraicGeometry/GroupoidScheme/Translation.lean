/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.GroupoidScheme

/-!
# Left translation in a groupoid scheme

A section of the source map chooses an arrow out of each object. Left translation
composes each arrow with the chosen arrow out of its target, giving an endomorphism
of the arrow scheme over the base.

When the object scheme is the spectrum of a field, a point of the arrow scheme
gives a source section if its residue-field spectrum maps isomorphically to the
object scheme via the source. This section passes through the chosen point and
defines left translation at that point.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- A source section and the identity of the arrow scheme form a composable pair after
pullback along the target map. -/
theorem leftTranslationComposable {S : Scheme.{u}} (G : GroupoidScheme S)
    (a : G.U ⟶ G.R) (ha : a ≫ G.s = 𝟙 G.U) :
    (G.t ≫ a) ≫ G.s = (𝟙 G.R) ≫ G.t := by
  -- The source section condition identifies the source of `a ∘ t` with the target of `𝟙`.
  calc
    (G.t ≫ a) ≫ G.s = G.t ≫ (a ≫ G.s) := by simp [Category.assoc]
    _ = G.t := by rw [ha, Category.comp_id]
    _ = (𝟙 G.R) ≫ G.t := by simp

/-- Left translation by a source section of a groupoid scheme. -/
def leftTranslation {S : Scheme.{u}} (G : GroupoidScheme S)
    (a : G.U ⟶ G.R) (ha : a ≫ G.s = 𝟙 G.U) : G.R ⟶ G.R :=
  G.compose (G.t ≫ a) (𝟙 G.R) (leftTranslationComposable G a ha)

/-- Left translation is the pointwise composite with the chosen source section. -/
theorem leftTranslation_def {S : Scheme.{u}} (G : GroupoidScheme S)
    (a : G.U ⟶ G.R) (ha : a ≫ G.s = 𝟙 G.U) :
    G.leftTranslation a ha =
      G.compose (G.t ≫ a) (𝟙 G.R) (leftTranslationComposable G a ha) := by
  -- This is the defining expression for left translation.
  rfl

/-- The underlying residue-field lift is a section of the source map. -/
theorem sourceLiftAtLeft_source {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] :
    (uIso.hom ≫
          inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom) ≫
        G.R.left.fromSpecResidueField r) ≫
      G.s.left = 𝟙 G.U.left := by
  -- Postcompose with `uIso.hom` and cancel the isomorphism to expose `inv ≫ hom`.
  rw [← cancel_mono uIso.hom]
  simp [Category.assoc]

/-- The explicit residue-field lift of a point is a morphism over the base scheme. -/
theorem sourceLiftAtOver {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] :
    (uIso.hom ≫
          inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom) ≫
        G.R.left.fromSpecResidueField r) ≫
      G.R.hom = G.U.hom := by
  -- The raw section identity upgrades to an equality over the base because `G.s` is over `S`.
  calc
    (uIso.hom ≫
          inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom) ≫
        G.R.left.fromSpecResidueField r) ≫
        G.R.hom =
      ((uIso.hom ≫
          inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom) ≫
        G.R.left.fromSpecResidueField r) ≫
        G.s.left) ≫
          G.U.hom := by
        simp [Category.assoc, Over.w G.s]
    _ = G.U.hom := by
      rw [sourceLiftAtLeft_source, Category.id_comp]

/-- The explicit source section through a residue-field point whose source residue map is
an isomorphism. -/
def sourceLiftAt {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] : G.U ⟶ G.R :=
  Over.homMk
    (uIso.hom ≫
        inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom) ≫
      G.R.left.fromSpecResidueField r)
    (sourceLiftAtOver G uIso r)

/-- The residue-field lift is a section of the source map. -/
theorem sourceLiftAt_source {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] :
    G.sourceLiftAt uIso r ≫ G.s = 𝟙 G.U := by
  -- The bundled section inherits the underlying source identity proved above.
  apply Over.OverMorphism.ext
  simpa [sourceLiftAt, Category.assoc] using
    G.sourceLiftAtLeft_source uIso r

/-- The residue-field lift sends the closed point corresponding to `U` to the chosen
point of the arrow scheme. -/
theorem sourceLiftAt_point {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] :
    (G.sourceLiftAt uIso r).left (uIso.inv (IsLocalRing.closedPoint K)) = r := by
  have hu :
      uIso.hom (uIso.inv (IsLocalRing.closedPoint K)) = IsLocalRing.closedPoint K := by
    -- The chosen point of `G.U.left` corresponds to the unique closed point of `Spec K`.
    exact Scheme.inv_hom_apply uIso (IsLocalRing.closedPoint K)
  have hclosed :
      inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)
          (IsLocalRing.closedPoint K) =
        IsLocalRing.closedPoint (G.R.left.residueField r) := by
    -- Both spectra of fields are subsingletons, so the inverse map sends the closed point
    -- to the unique point.
    exact Subsingleton.elim _ _
  -- Evaluate the explicit composite defining the residue-field lift at the chosen point.
  change
    G.R.left.fromSpecResidueField r
        (inv (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)
          (uIso.hom (uIso.inv (IsLocalRing.closedPoint K)))) = r
  rw [hu, hclosed]
  exact Scheme.fromSpecResidueField_apply r _

/-- Left translation by the explicit source lift of a residue-field point. -/
def leftTranslationAt {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] : G.R ⟶ G.R :=
  G.leftTranslation (G.sourceLiftAt uIso r) (G.sourceLiftAt_source uIso r)

/-- Translation at a residue-field point is composition with its explicit source lift. -/
theorem leftTranslationAt_def {S : Scheme.{u}} (G : GroupoidScheme S)
    {K : Type u} [Field K] (uIso : G.U.left ≅ Spec (.of K)) (r : G.R.left)
    [IsIso (G.R.left.fromSpecResidueField r ≫ G.s.left ≫ uIso.hom)] :
    G.leftTranslationAt uIso r =
      G.compose (G.t ≫ G.sourceLiftAt uIso r) (𝟙 G.R)
        (G.leftTranslationComposable (G.sourceLiftAt uIso r)
          (G.sourceLiftAt_source uIso r)) := by
  -- This is the defining expression for translation by the explicit lift.
  simpa [leftTranslationAt] using
    G.leftTranslation_def (G.sourceLiftAt uIso r) (G.sourceLiftAt_source uIso r)

end AlgebraicGeometry.GroupoidScheme
