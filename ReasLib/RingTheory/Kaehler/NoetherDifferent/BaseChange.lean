/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.RingTheory.Algebra.TensorProduct.BaseChange
public import ReasLib.RingTheory.Kaehler.NoetherDifferent

/-!
# Tensor base change and the Noether different

This module re-exports flatness for modules, comparison maps for tensor products
under base change, and the definition of the Noether different. The tensor product
maps include the map from an algebra's tensor square to the tensor square of its
scalar extension.
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u v w

namespace KaehlerDifferential

end KaehlerDifferential
