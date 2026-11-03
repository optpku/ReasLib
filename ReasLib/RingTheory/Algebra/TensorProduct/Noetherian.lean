/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Noetherian Algebras and Tensor Products

This leaf records reusable Noetherianity consequences of finite-type hypotheses.
The tensor-product conclusions are explicit owner theorems rather than global
instances: a tensor product can carry several algebra structures and its
orientation is part of the mathematical input, so installing these conclusions
globally would make typeclass search depend on an arbitrary presentation.

@stack 0CY6
@stack 045I
-/

@[expose] public section

universe u v w

open scoped TensorProduct

namespace Algebra.FiniteType

end Algebra.FiniteType

namespace Algebra.EssFiniteType

end Algebra.EssFiniteType
