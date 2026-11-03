/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.ProperFlatBaseChange
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 30.22.1
Let `A` be a Noetherian ring and set `S = Spec(A)`. Let `f : X ⟶ S` be a proper morphism of
schemes. Let `ℱ` be a coherent `𝒪_X`-module flat over `S`. Then `RΓ(X, ℱ)` is perfect, and its
derived scalar extension along every ring map `A → A'` is isomorphic to the derived global
sections of the base-changed module.
-/

