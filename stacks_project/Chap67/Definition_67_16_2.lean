/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Definition 67.16.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. The scheme-theoretic image of `f` is the smallest
closed subspace `Z ⊂ Y` through which `f` factors, as supplied by Lemma 67.16.1. -/
@[stacks 082Y] #check (AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage :
  ∀ {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}, (X ⟶ Y) → (X ⟶ Z) → (Z ⟶ Y) → Prop)

/- A least closed-subspace factorization of `f` is a scheme-theoretic image
factorization, recovering the smallest-closed-subspace wording. -/

