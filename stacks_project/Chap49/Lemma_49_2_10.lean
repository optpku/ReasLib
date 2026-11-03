/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange.Bijective
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u v

/- Lemma 49.2.10: if the quasi-finite homomorphism `A → B` is flat, then the
base-change map induces an isomorphism
`ω_{B/A} ⊗[B] B₁ → ω_{B₁/A₁}`. The tensor product is written with
`B₁` on the left, the canonical scalar-extension orientation in Lean. -/

