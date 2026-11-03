/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Coherent

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory SheafOfModules

universe u

/- Lemma 78.13.4: Let `B → S` be as in Section 78.3. Let `(U, R, s, t, c)` be a
groupoid in algebraic spaces over `B`. Assume that `U` and `R` are Noetherian and
that `s`, `t` are flat, quasi-compact, and quasi-separated. Then every quasi-coherent
module `(F, α)` on `(U, R, s, t, c)` is a filtered colimit of coherent modules, where
coherent means that the underlying `𝒪_U`-module is coherent. -/

