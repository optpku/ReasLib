/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Over
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (X : C)
variable (K L : FormalCoproduct.{w} (Over X)) (A : Type u') [Category.{v'} A]
variable (f : K ⟶ L)

/- Remark 85.15.5 (Variant for over an object) (1): SR(C, X) is
FormalCoproduct (Over X). A family K in this category has a localization site
whose component topologies are J.over (K.obj i).left. -/

/- Remark 85.15.5 (Variant for over an object) (2): sheaves on the family
localization decompose as families of sheaves on the source slice sites C/U_i. -/

/- Remark 85.15.5 (Variant for over an object) (3): the localization functor
lands in C/X and composes each arrow to U_i with the given arrow U_i ⟶ X. -/
@[stacks 0D89] #check (CategoryTheory.Limits.FormalCoproduct.Over.localization K :
  CategoryTheory.Limits.FormalCoproduct.Over.Site K ⥤ Over X)

/- Remark 85.15.5 (Variant for over an object) (4): an arrow f : K ⟶ L in
SR(C, X) induces a geometric morphism with left-exact inverse image and its
right-adjoint direct image, using sets in Type (max w u v). -/

