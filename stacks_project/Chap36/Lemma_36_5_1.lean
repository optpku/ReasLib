/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Acyclic

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 36.5.1: for an affine morphism, every termwise quasi-coherent complex
computes its unbounded derived pushforward; equivalently, the canonical comparison
from termwise pushforward to derived pushforward is invertible. -/

