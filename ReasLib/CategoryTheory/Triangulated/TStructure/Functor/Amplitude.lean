/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Bounds
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomological Amplitude of Functors

This file combines the independent lower and upper t-structure bounds into an interval-valued
cohomological amplitude.  The one-sided API remains available from the narrower `Bounds` leaf.
-/

open CategoryTheory
open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor.TStructure

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Stacks 07K7 and 07K8: a functor has cohomological amplitude `[p, q]` when it maps lower
bounds by `p` and upper bounds by `q`. -/
@[stacks 07K7, stacks 07K8]
def HasAmplitude (F : C ⥤ D) (tC : Triangulated.TStructure C)
    (tD : Triangulated.TStructure D) (p q : ℤ) : Prop :=
  MapsGE F tC tD p ∧ MapsLE F tC tD q

namespace HasAmplitude

variable {F G : C ⥤ D}
variable {tC : Triangulated.TStructure C} {tD : Triangulated.TStructure D}
variable {p q : ℤ}

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
variable {H : D ⥤ E} {tE : Triangulated.TStructure E} {r s : ℤ}

end HasAmplitude

end CategoryTheory.Functor.TStructure
