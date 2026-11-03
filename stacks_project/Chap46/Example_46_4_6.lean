/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Frobenius
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

variable (p : ℕ) [Fact p.Prime]

/- Example 46.4.6 (1): the module-valued functor whose value on `B` is its regular
module with scalar action `b • x = b ^ p * x`. -/

/- Example 46.4.6 (2): the fixed-base tangent functor is naturally isomorphic to
restriction of scalars along Frobenius. -/

/- Example 46.4.6 (3): the scalar action induced by functoriality in the module
argument is naturally isomorphic to the ordinary `B`-module structure. -/

/- Example 46.4.6 (4): the Frobenius-twisted and ordinary module actions do not
agree for every `ZMod p`-algebra and module. -/

/- Example 46.4.6 (5): the canonical tensor-to-tangent map for the argument-induced
module structure is zero. -/

