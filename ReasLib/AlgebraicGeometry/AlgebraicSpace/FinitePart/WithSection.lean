/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Finite-part spaces with a section

A morphism `f : X ⟶ Y` of algebraic spaces together with a section `σ` determines
the functor `(X / Y, σ)_fin` of finite-part pairs whose open contains the graph of
`σ`, and — when `f` is separated and locally of finite type — the representing
algebraic space with its étale morphism to `Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The two legs `1_T` and `σ ∘ a` agree over `Y` when `σ` is a section of `f`. -/
private theorem unitSection_condition {T : Over S} (a : ofOver T ⟶ Y) (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) : 𝟙 (ofOver T) ≫ a = (a ≫ σ) ≫ f := by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id]

/-- The graph morphism `(1_T, σ ∘ a) : T ⟶ T ×_Y X`. -/
@[no_expose]
def unitSection {T : Over S} (a : ofOver T ⟶ Y) (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) : ofOver T ⟶ pullback a f :=
  pullback.lift (𝟙 (ofOver T)) (a ≫ σ) (unitSection_condition a f σ hσ)

/-- The first component of the unit section is `1_T`. -/
theorem unitSection_fst {T : Over S} (a : ofOver T ⟶ Y) (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) : unitSection a f σ hσ ≫ pullback.fst a f = 𝟙 (ofOver T) := by
  exact pullback.lift_fst _ _ _

/-- The second component of the unit section is `σ ∘ a`. -/
theorem unitSection_snd {T : Over S} (a : ofOver T ⟶ Y) (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) : unitSection a f σ hσ ≫ pullback.snd a f = a ≫ σ := by
  exact pullback.lift_snd _ _ _

namespace WithSection

end WithSection

end AlgebraicGeometry.AlgebraicSpace.FinitePart
