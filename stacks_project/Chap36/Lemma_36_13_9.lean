/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Support
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 36.13.9: on a quasi-compact quasi-separated scheme, a morphism from a perfect
object of `D_QCoh(𝒪_X)` to one supported on `X.zeroLocus {f}` is annihilated by a power
of the global section `f`. -/

