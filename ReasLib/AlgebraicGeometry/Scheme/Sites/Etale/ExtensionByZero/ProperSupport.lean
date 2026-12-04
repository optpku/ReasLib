/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZeroComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperSupport
public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Proper support and extension by zero on the small étale site

This module imports the proper support condition for sections of small
étale sheaves. The local context fixes an abelian sheaf on the source of a
separated étale morphism, with left Kan extension along opposite étale
restriction and weak abelian sheafification on the target.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] [IsSeparated j]

variable
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]

variable (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})

end AlgebraicGeometry.Scheme.Etale

end
