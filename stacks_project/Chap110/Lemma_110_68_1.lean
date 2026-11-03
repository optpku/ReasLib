/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedBaseChange

/-!
# Derived base change need not lift through D(A ⊗[R] R')
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

/- Lemma 110.68.1: derived base change on modules need not lift to a triangulated
functor `D(A) ⥤ D(A ⊗[R] R')` after restriction to `D(R')`. -/

