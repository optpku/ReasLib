/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent.Finite
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.60.8: a finite morphism of schemes is pseudo-coherent if and only if
the pushforward of its structure sheaf is pseudo-coherent as a module. -/

