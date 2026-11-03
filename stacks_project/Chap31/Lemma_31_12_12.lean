/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.OpenComplement
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open scoped ENat

universe u

/- Lemma 31.12.12: let `X` be an integral locally Noetherian scheme and let `U` be an open
subscheme whose complementary points have local-ring depth at least two. Then canonical pullback
and pushforward give an equivalence between coherent reflexive modules on `X` and on `U`. -/

