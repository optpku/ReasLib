/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.DegreeTwo
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.23.2: let `k` be an algebraically closed field, let `X` be a proper `k`-scheme, and
let `L` be an invertible `𝒪_X`-module. If sections restrict surjectively to every zero-dimensional
closed subscheme of degree two, then `L` is very ample on `X` over `k`. -/

