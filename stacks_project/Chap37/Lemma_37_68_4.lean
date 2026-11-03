/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.RelativeHom.QuasiFinite

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 37.68.4: if `Z ⟶ S` is finite locally free and `X ⟶ S` is separated
and locally quasi-finite, then `Mor_S(Z, X)` is representable by a scheme over `S`. -/

