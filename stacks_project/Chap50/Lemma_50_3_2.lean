/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Pushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 50.3.2: If `p : X ⟶ S` is quasi-compact and quasi-separated, then the derived
pushforward of the relative de Rham complex has quasicoherent cohomology on `S`. -/

