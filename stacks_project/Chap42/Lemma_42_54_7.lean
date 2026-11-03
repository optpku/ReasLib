/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ZeroScheme

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 42.54.7: for a scheme locally of finite type over a situation `(S, δ)`, the
degree-one Gysin bivariant class of a zero-scheme triple `(ℒ, s, i : D ⟶ X)` equals the
degree-one virtual-normal class `c(D ⟶ X, 𝒩)` formed from `𝒩 = i*ℒ`. -/

