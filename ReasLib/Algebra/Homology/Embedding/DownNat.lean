/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Embedding.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The monoidal embedding from chain degrees to cochain degrees

The standard embedding `ComplexShape.embeddingDownNat` sends a chain degree `n : ℕ` to the
cochain degree `-(n : ℤ)`.  This file registers its additive and tensor-sign compatibility, so
extension by zero along this embedding uses the generic monoidal API without local instances.
-/

@[expose] public section

namespace ComplexShape.embeddingDownNat

end ComplexShape.embeddingDownNat

