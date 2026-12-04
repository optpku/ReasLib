/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Tangent
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Imports for right exactness of module-valued functors

This module re-exports semilinear transition maps and the induced maps on
tensor products for morphisms of algebra–module pairs. It also brings together
finite presentation of modules, module constructions from minimal axioms,
and additive functors.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

end ModuleValuedFunctor
