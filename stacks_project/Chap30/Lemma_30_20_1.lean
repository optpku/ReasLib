/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 30.20.1: let `A` be a Noetherian ring and `I ⊂ A` an ideal. If
`f : X ⟶ Spec A` is proper and `F` is coherent, then for every `p` the direct sum
`⨁ n : ℕ, H^p(X, I^n F)`, with its canonical Rees algebra action, is finite. -/

