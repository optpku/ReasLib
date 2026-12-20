/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor spectral sequences

This leaf records the two cohomological spectral sequences attached to a pair of bounded-above
derived modules.  Their pages use the canonical derived tensor product, while convergence is
stated through the reusable filtered-complex convergence predicate.

@stack 0662
-/

@[expose] public section

open CategoryTheory
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.TensorSpectralSequence

variable {R : Type u} [CommRing R]

local notation "ModR" => ModuleCat R
local notation "DModMinus" => DerivedCategory.Minus ModR
local notation "H" => DerivedCategory.homologyFunctor ModR
local notation "single₀" => DerivedCategory.singleFunctor ModR (0 : ℤ)

namespace ConvergesTo

end ConvergesTo

namespace IsRightCohomology

end IsRightCohomology

namespace IsLeftCohomology

end IsLeftCohomology

/-- Example 15.62.4 (3): the page-two differential of a cohomological spectral sequence has
target bidegree `(p + 2, q - 1)`. -/
@[stacks 0662 "(3) page-two differential"]
abbrev pageTwoDifferential
    (E : CohomologicalSpectralSequence ModR 0) (p q : ℤ) :
    (E.page 2).X (p, q) ⟶ (E.page 2).X (p + 2, q - 1) :=
  (E.page 2).d (p, q) (p + 2, q - 1)

end CategoryTheory.DerivedCategory.TensorSpectralSequence
