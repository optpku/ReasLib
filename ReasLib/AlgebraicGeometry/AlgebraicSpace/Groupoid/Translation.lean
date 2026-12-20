/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Left translation for groupoids in algebraic spaces

A source section determines left translation on the arrow space. An arrow with
invertible source composite determines such a section by source normalization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- Left translation by a source section of a groupoid in algebraic spaces. -/
def leftTranslation {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (a : G.U ⟶ G.R) (ha : a ≫ G.s = 𝟙 G.U) :
    G.R ⟶ G.R :=
  G.compose (G.t ≫ a) (𝟙 G.R) (by
    rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

/-- Left translation is the pointwise composite with the chosen source section. -/
theorem leftTranslation_def {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (a : G.U ⟶ G.R) (ha : a ≫ G.s = 𝟙 G.U) :
    G.leftTranslation a ha =
      G.compose (G.t ≫ a) (𝟙 G.R) (by
        rw [Category.assoc, ha, Category.comp_id, Category.id_comp]) := rfl

/-- An arrow with invertible source composite gives a source section by precomposition
with the inverse source automorphism. -/
def sourceSection {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (r : G.U.left ⟶ G.R.left)
    [IsIso (r ≫ G.s.left)] : G.U ⟶ G.R :=
  Over.homMk (inv (r ≫ G.s.left) ≫ r) (by
    calc
      (inv (r ≫ G.s.left) ≫ r) ≫ G.R.hom =
          inv (r ≫ G.s.left) ≫ (r ≫ G.s.left) ≫ G.U.hom := by
            rw [Category.assoc, ← Over.w G.s]
            simp only [Category.assoc]
      _ = G.U.hom := by rw [IsIso.inv_hom_id_assoc])

end AlgebraicGeometry.GroupoidAlgebraicSpace
