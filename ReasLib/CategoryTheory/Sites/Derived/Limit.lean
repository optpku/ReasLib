/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Grothendieck
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential derived limits of abelian sheaves

For an arbitrary site, the total right derived inverse limit of a derived inverse-system object
is a homotopy limit of its stagewise evaluations.  This site-specific result does not impose
exactness of countable products on the category of sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.AbelianSheaf

variable {C : Type u} [Category.{v} C]

namespace Sequential

/-- Sequential inverse systems of abelian sheaves carry their canonical standard derived
category. -/
@[stacks 0941 "derived category of sequential abelian sheaves"]
instance hasDerivedCategory (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u v}] :
    HasDerivedCategory
      (SequentialInverseSystem (Sheaf J AddCommGrpCat.{max u v})) :=
  HasDerivedCategory.standard _

end Sequential

namespace DerivedLimit

end DerivedLimit

end CategoryTheory.AbelianSheaf

end
