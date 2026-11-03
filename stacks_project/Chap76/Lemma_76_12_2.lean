/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood.UniversalProperty
import StacksCheckRecall

/-!
# Universal property of infinitesimal neighbourhoods of immersions of algebraic spaces

The first-order (resp. `n`th-order) infinitesimal neighbourhood of an immersion
of algebraic spaces is universal among first-order (resp. `n`th-order)
thickenings over the ambient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.12.2 (1): every first-order thickening over the ambient algebraic
space uniquely factors through the first-order infinitesimal neighbourhood of an
immersion. -/

/- Lemma 76.12.2 (2): for `1 ≤ n`, every `n`th-order thickening over the ambient
algebraic space uniquely factors through the `n`th infinitesimal neighbourhood of
an immersion. -/

/- A first-order or finite-order thickening square over `X` admits a unique
morphism of thickenings over `X` to the infinitesimal neighbourhood, with
prescribed map on the closed subspace. -/

