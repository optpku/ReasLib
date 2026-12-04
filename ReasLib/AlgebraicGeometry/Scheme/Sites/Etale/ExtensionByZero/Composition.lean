/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Composition of étale extension by zero

For composable étale maps `j : A ⟶ B` and `k : B ⟶ C`, the comparison for
sheaves of modules relates extension by zero along `j ≫ k` to successive
extension by zero along `j` and `k`. The setup uses weak sheafification on
all three small étale sites and left Kan extensions along the opposites of
the three étale restriction functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {A B C : Scheme.{u}} (j : A ⟶ B) (k : B ⟶ C) [Etale j] [Etale k]
variable (Λ : Type v) [CommRing Λ]

variable [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify C.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ F : A.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction k).op.HasLeftKanExtension F]
variable [∀ F : A.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (j ≫ k)).op.HasLeftKanExtension F]

end AlgebraicGeometry.Scheme.Etale

end
