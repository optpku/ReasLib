/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.Tensor
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u v w x

/- Lemma 45.12.3: if `E` is finite locally free of constant rank `r` and `L` is
invertible, then the `i`-th Chern class of `E ⊗ L` is the binomial sum of the
Chern classes of `E` and powers of the first Chern class of `L`. -/

