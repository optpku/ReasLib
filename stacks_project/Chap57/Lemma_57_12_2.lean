/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FourierMukai.Sibling
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

/- Lemma 57.12.2: a base-linear exact functor preserving coherent sheaves has a sibling
Fourier–Mukai transform with coherent source-flat kernel and support finite over the target. -/

