/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of Sequential Homotopy Limits

This derived-category application states the Milnor short exact sequence for cohomology of a
sequential homotopy limit.  The homotopy-limit hypothesis uses the presentation-independent
predicate `HomotopyLimit.IsOf`; exactness of the countable product is an explicit mathematical
input.

The theorem is not part of the generic pretriangulated homotopy-limit umbrella: its observer is
the derived-category cohomology functor.
@stack 07KY
@stack 0EGS
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.HomotopyLimit.IsOf

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasLimitsOfShape ℕᵒᵖ C]

end CategoryTheory.HomotopyLimit.IsOf

end
