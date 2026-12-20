/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Functor.Composition
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Functor.Naturality.Plus
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus

@[expose] public section

/-!
# Functoriality of bounded homotopy categories

This file compares termwise mapping before passage to the homotopy category with mapping after
passage to the homotopy category. Pointwise computation for the bounded homotopy functors lives
in `Bounded.Map.Computation`.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor

namespace Homotopy

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]

/-- Mapping a bounded-below cochain complex termwise and then passing to the homotopy category
agrees with first passing to the homotopy category and then applying the induced functor. -/
@[stacks 014X "bounded-below cochain-to-homotopy comparison"]
def Plus.quotientIso (F : C ⥤ D) [F.Additive] :
    F.mapCochainComplexPlus ⋙ HomotopyCategory.Plus.quotient D ≅
      HomotopyCategory.Plus.quotient C ⋙ F.mapHomotopyCategoryPlus :=
  ((HomotopyCategory.Plus.fullyFaithfulι D).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
      (F.mapHomotopyCategoryFactors (up ℤ)).symm)

section Checks

variable [HasZeroObject C] [HasZeroObject D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  (F : C ⥤ D) [F.Additive]

end Checks

end Homotopy

end Functor

end CategoryTheory
