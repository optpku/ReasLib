/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Topos
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Internal Hom and family localization

Push-pull along family localization is internal Hom out of the corresponding
coproduct of sheafified representables.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped SemiRepresentableFamily

universe w u v

noncomputable section

namespace CategoryTheory.Sheaf.HomRepresentable

open SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} (K : FormalCoproduct.{w} C)
variable [HasWeakSheafify J (Type (max w u v))]

variable [∀ P : (OverSite K)ᵒᵖ ⥤ Type (max w u v),
  (SemiRepresentableFamily.forget K).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Sheaf.HomRepresentable
