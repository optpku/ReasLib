/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Linearity
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Imports for adequacy and flat base change

This module re-exports kernel presentations for module-valued functors and the
flat base change condition. That condition asks for the canonical
extension-of-scalars map to be an isomorphism along every flat algebra map.
The imports also provide descent for modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingHom

universe u v w

variable {A : CommRingCat.{u}}
variable {𝓕 : Type v} [Category.{w} 𝓕] [HasZeroMorphisms 𝓕] [HasKernels 𝓕]

namespace Adequate

end Adequate

namespace ModuleValuedFunctor.TensorAdequate

end ModuleValuedFunctor.TensorAdequate
