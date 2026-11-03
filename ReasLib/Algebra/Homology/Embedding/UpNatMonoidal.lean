/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.Embedding.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Monoidal support for the nonnegative-to-integer embedding

The Cech row complex is indexed by `ℕ`, while the total complex uses `ℤ`.  This leaf registers
the canonical additivity and tensor-sign facts for `ComplexShape.embeddingUpNat`, so the generic
extension-by-zero tensor comparison can be used without proof-local instances.
-/

@[expose] public section

namespace ComplexShape.embeddingUpNat

end ComplexShape.embeddingUpNat

end
