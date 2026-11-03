/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.AbsoluteWeakNormalization
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 38.38.4: for a functorial choice `awn` of absolute weak normalizations,
the rule sending `X ⟶ S` to `Γ(awn.obj X, 𝒪_(awn.obj X))` is a sheaf of rings on
the big `ph` site `(Sch/S)_{ph}`. -/

