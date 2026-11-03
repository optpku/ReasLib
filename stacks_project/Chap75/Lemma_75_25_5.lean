/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Pushforward

/-!
# Derived pushforward of pseudo-coherent complexes

Along a flat, proper morphism of finite presentation of algebraic spaces, derived
pushforward sends pseudo-coherent objects of `D(𝒪_X)` to pseudo-coherent objects of
`D(𝒪_Y)`, and formation of that pushforward commutes with arbitrary cartesian base
change.
-/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits

universe u

/- Lemma 75.25.5 (1): let `S` be a scheme and let `f : X ⟶ Y` be a flat, proper
morphism of finite presentation of algebraic spaces over `S`. If `E` in `D(𝒪_X)` is
pseudo-coherent, then `(Modules.moduleDerivedPushforward f).obj E` is a pseudo-coherent
object of `D(𝒪_Y)`. -/

/- Lemma 75.25.5 (2): let `S` be a scheme and let `f : X ⟶ Y` be a flat, proper
morphism of finite presentation of algebraic spaces over `S`. If `E` in `D(𝒪_X)` is
pseudo-coherent, then for every cartesian square of algebraic spaces over `S` the
component of `DerivedBaseChange.map` at `E` is an isomorphism. -/

