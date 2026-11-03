/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeTheoreticSupport.Proper
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 75.7.7: for a locally of finite type morphism `f : X ⟶ Y` of algebraic
spaces over a scheme `S` and a finite-type quasi-coherent `𝒪_X`-module `F`,
properness of the support of `F` over `Y`, properness of the scheme-theoretic
support of `F` over `Y`, and descent from a proper closed subspace are
equivalent. -/

