/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZeroComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ModuleSheaf
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain

/-!
# The derived comparison from extension by zero to direct image

For a separated étale morphism, the canonical sheaf comparison descends through
the exact extension-by-zero functor to a comparison with derived direct image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U T : Scheme.{u}} (j : U ⟶ T) [Etale j] [IsSeparated j]
variable {Λ : Type u} [Ring Λ]
variable [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ V : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (etaleRestriction j).op.HasLeftKanExtension F]

end AlgebraicGeometry.Scheme.Etale

end
