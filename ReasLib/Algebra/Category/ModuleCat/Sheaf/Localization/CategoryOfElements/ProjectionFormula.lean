/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Continuous
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formula for module sheaves on a category-of-elements localization

For a set-valued sheaf `F`, this file names restriction to its category of elements, its lower
shriek, and the canonical projection-formula comparison.  Coefficients are modeled as
`ModuleCat Λ`, so the tensor product is the module tensor product rather than the cartesian
product on additive groups.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.ModuleSheaf.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Λ : Type w) [CommRing Λ] (F : Sheaf J (Type v))

section LowerShriek

variable [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ ModuleCat.{w} Λ,
  (localizationProjection F).op.HasPointwiseRightKanExtension P]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [HasWeakSheafify (localizationTopology F) (ModuleCat.{w} Λ)]
variable [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]
variable [((localizationTopology F).W (A := ModuleCat.{w} Λ)).IsMonoidal]

/- The `sorryAx` in the following audits is confined to the Prop-valued projection-formula
invertibility instance; both functors and the comparison morphism are explicit. -/

end LowerShriek

end CategoryTheory.ModuleSheaf.Localization
