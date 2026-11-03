/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CountableGeneration
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

universe u

/- Lemma 36.33.3: an object of `D_QCoh(𝒪_X)` is a sequential homotopy colimit
of perfect objects of `D(𝒪_X)` if and only if all of its cohomology sheaves have
countable sections on every affine open. -/

