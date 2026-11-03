/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Representable

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap67.Definition_67_4_2_Separation

/-!
# Representable morphisms of algebraic spaces and separation axioms

A representable morphism of algebraic spaces is locally separated. It is
separated (resp. quasi-separated) in the diagonal sense of Definition 67.4.2
if and only if it is separated (resp. quasi-separated) in the representable
sense of Section 67.3. On morphisms of schemes over `S` these two senses agree
with ordinary scheme-morphism (quasi-)separatedness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.4.13 (1): let `S` be a scheme and let `f : X ⟶ Y` be a representable
morphism of algebraic spaces over `S`. Then `f` is locally separated. -/

/- Lemma 67.4.13 (2): let `S` be a scheme and let `f : X ⟶ Y` be a representable
morphism of algebraic spaces over `S`. Then `f` is separated in the sense of
Definition 67.4.2 if and only if `f` is separated in the sense of Section 67.3. -/

/- Lemma 67.4.13 (3): let `S` be a scheme and let `f : X ⟶ Y` be a representable
morphism of algebraic spaces over `S`. Then `f` is quasi-separated in the sense of
Definition 67.4.2 if and only if `f` is quasi-separated in the sense of
Section 67.3. -/

/- Lemma 67.4.13 (4): let `S` be a scheme and let `h : U ⟶ V` be a morphism of
schemes over `S`. Then the induced morphism of algebraic spaces is separated in
the sense of Definition 67.4.2 if and only if `h.left` is separated as a
morphism of schemes. -/

/- Lemma 67.4.13 (5): let `S` be a scheme and let `h : U ⟶ V` be a morphism of
schemes over `S`. Then the induced morphism of algebraic spaces is
quasi-separated in the sense of Definition 67.4.2 if and only if `h.left` is
quasi-separated as a morphism of schemes. -/

end AlgebraicGeometry.AlgebraicSpace
