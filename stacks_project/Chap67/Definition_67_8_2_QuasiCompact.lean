/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import stacks_project.Chap65.Definition_65_6_3_Hom
public import stacks_project.Chap66.Definition_66_5_1_QuasiCompact

/-!
# Quasi-compact morphisms of algebraic spaces

The canonical owner supplies the original quasi-compactness predicate, its
universal-base-change description, and the identity, isomorphism and pullback APIs.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits MorphismProperty

universe u

#check (@quasiCompactSource : {S : Scheme.{u}} → MorphismProperty (AlgebraicSpace S))

#check (QuasiCompact : {S : Scheme.{u}} → {X Y : AlgebraicSpace S} → (X ⟶ Y) → Prop)

