/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing

/-!
# Imports for comparing relative dualizing modules

This module re-exports the relative dualizing module setup. The exported
material includes linear duals, tensor products with their right-factor
module structure, and the theory of basic open immersions and quasi-finite
algebras of finite type.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
