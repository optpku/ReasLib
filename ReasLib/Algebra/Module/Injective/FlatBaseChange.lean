/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.FlatLocal

/-!
# Flat base change and injective modules

This module reexports `ReasLib.Algebra.Module.Injective.FlatLocal`, bringing
together flatness, local ring residue fields, and injective modules under
change of rings. The exports also cover injective hulls and tensor products
with right modules.
-/

@[expose] public section

open scoped TensorProduct TensorProduct.Right

universe u v w

