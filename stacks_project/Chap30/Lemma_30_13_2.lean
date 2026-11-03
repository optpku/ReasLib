/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Pushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 30.13.2: for an affine morphism `f : Y ⟶ X`, a quasi-coherent module `ℱ` on `Y`,
and ideal-sheaf data `I` on `X`, multiplication of `f_*ℱ` by `I` equals the pushforward of
multiplication of `ℱ` by the pulled-back ideal. -/

