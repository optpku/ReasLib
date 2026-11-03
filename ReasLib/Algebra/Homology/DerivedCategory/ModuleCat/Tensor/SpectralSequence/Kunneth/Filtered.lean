/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.Filtration.Complex.Cochain
public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence

@[expose] public section

/-!
# The filtered Künneth spectral sequence

@stack 0H7Y
-/

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators DerivedTensorProduct

noncomputable section

universe u

-- Local instance justification (instance diamond): fix the standard derived-category model only
-- while stating the canonical filtered tensor comparison.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.Kunneth.Filtered

variable {R : Type u} [CommRing R]

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)

end CategoryTheory.Kunneth.Filtered
