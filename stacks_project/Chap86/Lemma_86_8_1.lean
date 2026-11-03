/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.Coproduct
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

universe u

/- Lemma 86.8.1: if `Y` is a quasi-compact and quasi-separated algebraic space over a
scheme `S` and `f : X ⟶ Y` is proper, flat, and of finite presentation, then any right
adjoint `a` of `Rf_*` on `DerivedQCoh` (Lemma 86.3.1) commutes with arbitrary direct
sums. -/

