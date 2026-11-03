/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.OpenImmersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 70.9.8: let `S` be a scheme. Let `X` be a quasi-compact and quasi-separated algebraic
space over `S`. Let `U ⊂ X` be a quasi-compact open. Let `F` be a quasi-coherent `𝒪_X`-module.
Let `G ⊂ F|_U` be a quasi-coherent `𝒪_U`-submodule of finite type. Then there exists a
quasi-coherent finite-type submodule `G' ⊂ F` such that `G'|_U = G`. -/

