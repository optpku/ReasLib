/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.Stalk

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.42.2: let `f : X ⟶ S` be a finite type morphism of schemes and `x : X`. If the
induced stalk map is an isomorphism, `S` is reduced, and `S` has finitely many irreducible
components, then `f` restricts to an open immersion on an open neighborhood of `x`. -/

