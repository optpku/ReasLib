/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Pushforward

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 36.12.6: for a finite morphism `f : X ⟶ Y` whose pushed-forward structure sheaf is
pseudo-coherent, `E` is `m`-pseudo-coherent if and only if its derived pushforward is
`m`-pseudo-coherent. -/

