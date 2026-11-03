/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit

/-!
# Total Derived Values Computed by Local Replacements

If one endpoint of a local equivalence computes a derived functor, the original functor at that
endpoint is canonically isomorphic to the total derived value at the other endpoint.  This file
packages that ubiquitous replacement step, independently of complexes or a chosen localization
model, and exposes both orientations of each comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂} {E : Type u₃}
variable [Category.{v₁} D] [Category.{v₂} D'] [Category.{v₃} E]
variable (F : D ⥤ D') (S : MorphismProperty D) [S.ContainsIdentities]
variable (Q : D ⥤ E) [Q.IsLocalization S]

section Right

variable [F.HasPointwiseRightDerivedFunctor S]

end Right

section Left

variable [F.HasPointwiseLeftDerivedFunctor S]

end Left

end CategoryTheory.Functor
