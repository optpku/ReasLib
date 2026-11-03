/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery.ProjectiveSpace

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.39.6: let `f : X ⟶ S` be a finite-type morphism of schemes and let
`𝓛` be an invertible sheaf on `X`. Then `𝓛` is `f`-relatively very ample if and
only if there is an open cover `S = ⋃ V_j` such that, for every `j`, the inverse-image open
`X_j = f^{-1}(V_j)` admits an immersion over `V_j` into projective space
`projectiveSpace V_j n_j` and the restriction of `𝓛` to `X_j` is isomorphic to the
pullback of the tautological sheaf `𝒪(1)`. -/

