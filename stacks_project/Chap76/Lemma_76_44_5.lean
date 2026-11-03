/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 76.44.5 (1): Let `S` be a scheme. Let `i : Z ⟶ X` be a Koszul-regular
immersion of algebraic spaces over `S`. Let `f : X' ⟶ X` be a flat morphism of
algebraic spaces over `S`. Then `pullback.snd i f : Z ×[X] X' ⟶ X'` is a
Koszul-regular immersion. -/

/- Lemma 76.44.5 (2): Let `S` be a scheme. Let `i : Z ⟶ X` be an `H₁`-regular
immersion of algebraic spaces over `S`. Let `f : X' ⟶ X` be a flat morphism of
algebraic spaces over `S`. Then `pullback.snd i f : Z ×[X] X' ⟶ X'` is an
`H₁`-regular immersion. -/

/- Lemma 76.44.5 (3): Let `S` be a scheme. Let `i : Z ⟶ X` be a quasi-regular
immersion of algebraic spaces over `S`. Let `f : X' ⟶ X` be a flat morphism of
algebraic spaces over `S`. Then `pullback.snd i f : Z ×[X] X' ⟶ X'` is a
quasi-regular immersion. -/

