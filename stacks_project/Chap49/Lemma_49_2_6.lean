/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Transitivity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule Algebra.RelativeDual TensorProduct TensorProduct.Right

universe u

/- Lemma 49.2.6: for quasi-finite homomorphisms of Noetherian rings `A → B → C`,
the finite-open models define the canonical map
`ω_{B/A} ⊗[B] ω_{C/B} → ω_{C/A}`. Here `B ⊗[B'] C'` is the finite `B`-model
of `C`; the source is canonically normalized by tensor reassociation and flat
dual base change before composing relative duals. -/

/- On normalized pure tensors, the map is dual composition followed by scalar extension. -/

