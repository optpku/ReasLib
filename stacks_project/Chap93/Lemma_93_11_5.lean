/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.AlgebraicSpace.Hull

/-! # Hulls and prorepresentability of algebraic-space deformations -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Functor

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (X : AlgebraicSpace (Spec (CommRingCat.of k)))
variable 
  [ArtinianLocalAlgCat.IsClassical Λ k]

/- Lemma 93.11.5 (1). Over a classical complete local base, the functor of
isomorphism classes of deformations of a proper algebraic space has a hull. -/

/- Lemma 93.11.5 (2). With the same properness and classical assumptions, vanishing
k-derivations of the structure sheaf imply that the functor is prorepresentable. -/

