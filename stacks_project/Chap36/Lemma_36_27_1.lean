/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

universe u

/- Lemma 36.27.1: if `f : X ⟶ S` is locally of finite type with `S` Noetherian,
and `E` has bounded coherent cohomology, degreewise proper support over `S`, and finite Tor
dimension over `f⁻¹𝒪_S`, then its derived pushforward is perfect. -/

