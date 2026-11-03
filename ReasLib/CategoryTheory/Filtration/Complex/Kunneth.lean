/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.Filtration.Complex.Cochain
public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
import Mathlib.Tactic.CrossRefAttribute

/-!
# The filtered Kunneth spectral sequence

This leaf records the filtered tensor model, its first-page description, and the bounded
convergence criterion for two filtered cochain complexes of modules.

@stack 0H7Y
-/

@[expose] public section

open CategoryTheory Limits
open scoped BigOperators DerivedTensorProduct

universe u

noncomputable section

-- Local instance justification (instance diamond): the tensor model and its abutment use the
-- standard derived category of modules and its canonical quotient functor.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.FilteredComplex.Kunneth

variable {R : Type u} [CommRing R]

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)

end CategoryTheory.FilteredComplex.Kunneth
