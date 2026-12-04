/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing
public import ReasLib.RingTheory.Kaehler.NoetherDifferent.AnnihilatorBaseChange

/-!
# Relative dualizing modules and the Noether different

This module brings together the linear-dual and tensor-product setup for
relative dualizing modules and the open-immersion imports for the Noether
different. It also re-exports linear isomorphisms and the right-factor
module structure on tensor products used in this setting.
-/

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
