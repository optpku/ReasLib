/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedK0.FinitePushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
  (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
  (π : X ⟶ Y) [IsFinite π.left] (k : ℤ)

/- Lemma 42.23.3 (1): finite pushforward on coherent sheaves is an exact functor. -/

/- Lemma 42.23.3 (2): finite pushforward restricts to an exact functor on coherent sheaves
with relative support dimension at most `k`. -/

/- Lemma 42.23.3 (3): finite pushforward induces a homomorphism on the `K₀` groups of the
support-dimension filtration. -/

/- Lemma 42.23.3 (4): finite pushforward induces a homomorphism on the dimension-graded
coherent `K₀` groups. -/

/- Lemma 42.23.3 (5): the cycle-to-graded-`K₀` comparison commutes with finite pushforward. -/

/- Lemma 42.23.3 (6): the graded-`K₀`-to-cycle comparison commutes with finite pushforward. -/

