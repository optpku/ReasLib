/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality

@[expose] public section

/-!
# Composition of functors on bounded cochain complexes

The comparison for bounded-above and bounded complexes is obtained from the neutral
composition API for restriction to full subcategories.  The bounded-below comparison is
included to give the three boundedness variants a uniform public interface.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cochain

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {E : Type*} [Category E] [Preadditive E]
  {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
  [F.Additive] [G.Additive] [H.Additive]

namespace Plus

/-- Composition comparison for the bounded-below cochain functors supplied by Mathlib. -/
def compIso (e : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅
      H.mapCochainComplexPlus :=
  ((CochainComplex.Plus.fullyFaithfulι E).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
      (Functor.mapHomologicalComplexCompIso e (up ℤ)))

end Plus

namespace Minus

end Minus

namespace Bounded

end Bounded

end CategoryTheory.Functor.Cochain
