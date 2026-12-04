/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Cokernel

/-!
# Kernel presentations and cokernel tools

This module re-exports the adequacy and cokernel imports. It brings together
kernel presentations by module maps, including finite free presentations,
with the exactness of restriction of scalars on module categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace ModuleValuedFunctor

namespace Adequate

end Adequate

end ModuleValuedFunctor
