/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Endomorphism.UniqueUpToInvertible

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

/- Lemma 59.62.1: if finite locally free positive-rank `𝒪_S`-modules `F` and `G` have
isomorphic internal endomorphism algebras, then `G` is obtained from `F` by tensoring with an
invertible module; the final equality says that this tensor isomorphism induces the given
endomorphism-algebra isomorphism. -/

