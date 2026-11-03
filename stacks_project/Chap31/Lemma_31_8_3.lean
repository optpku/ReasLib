/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Relative.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 31.8.3: for a finite morphism `i : Z ⟶ X`, pushforward carries the relative weak
assassin of a quasicoherent module over `Z/S` exactly to its image in `X`. -/

