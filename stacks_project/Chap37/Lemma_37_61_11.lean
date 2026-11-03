/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.TorDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.61.11: for a pseudo-coherent morphism of schemes, perfectness, local finite
Tor dimension of the structure sheaf over the inverse-image structure sheaf, and finite Tor
dimension of every stalk map are equivalent. -/

