/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Isomorphism

/-!
# Lemma 71.12.4

With the hypotheses and notation of Lemma 71.12.1, if the nonnegative graded pieces of
ψ are isomorphisms in all sufficiently large degrees, then U(ψ) equals Q, the induced
map r_ψ : Q ⟶ P is an isomorphism, and each twist comparison
θ : r_ψ^* 𝒪_P(n) ⟶ 𝒪_Q(n) is an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
open SheafOfModules.RingedSite

universe u

/- Lemma 71.12.4 (1)
Eventual isomorphy of 𝒜_d → ℬ_d for d ≫ 0 makes the natural domain all of Q,
expressed as invertibility of the domain inclusion.
-/

/- Lemma 71.12.4 (2)
The full-source morphism r_ψ : Q ⟶ P is then an isomorphism.
-/

/- Lemma 71.12.4 (3)
Each full-source integral-twist comparison θ : r_ψ^* 𝒪_P(n) ⟶ 𝒪_Q(n) is an isomorphism.
-/

