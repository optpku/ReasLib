/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Colocalization
import StacksCheckRecall

/-!
# Lemma 104.5.4

For an algebraic stack `X` and `E` in `D_{LQCoh^{fbc}}(𝒪_X)`, there is a
canonical distinguished triangle `E' ⟶ E ⟶ P ⟶ E'⟦1⟧` in
`D_{LQCoh^{fbc}}(𝒪_X)` with `P` in `D_{Parasitic ∩ LQCoh^{fbc}}(𝒪_X)` and
`Hom_{D(𝒪_X)}(E', P') = 0` for every such `P'`. The canonical `E'` is
`Lg_! g^* E` along the flat-fppf morphism of Lemma 103.14.2.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open AlgebraicGeometry.GroupoidsOver CategoryTheory.Pretriangulated

universe u

/- Lemma 104.5.4: the canonical counit admits a distinguished completion with
parasitic third vertex; its source is left-orthogonal to parasitic-LQCoh objects,
and such completions are canonical up to unique isomorphism fixing E. -/

