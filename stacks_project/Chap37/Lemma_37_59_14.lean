/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Homology
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.59.14: a locally bounded-above derived `𝒪_X`-module whose homology in
degree `i` is `(m - i)`-pseudo-coherent over `S` is `m`-pseudo-coherent over `S`. -/

