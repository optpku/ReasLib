/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.ClosedImmersion

/-!
# Lemma 71.12.3

With the Lemma 71.12.1 setup, if 𝒜_d ⟶ ℬ_d is surjective for d ≫ 0, then
U(ψ) = Q, r_ψ : Q ⟶ P is a closed immersion, and each
θ : r_ψ^* 𝒪_P(n) ⟶ 𝒪_Q(n) is surjective, but not an isomorphism in general
even if 𝒜 ⟶ ℬ is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
open SheafOfModules.RingedSite

universe u

/- Lemma 71.12.3 (1)
With hypotheses and notation as in Lemma 71.12.1, if 𝒜_d ⟶ ℬ_d is an
epimorphism for d ≫ 0, then U(ψ) = Q.
-/

/- Lemma 71.12.3 (2)
The induced morphism r_ψ : Q ⟶ P is a closed immersion.
-/

/- Lemma 71.12.3 (3)
The maps θ : r_ψ^* 𝒪_P(n) ⟶ 𝒪_Q(n) are surjective, but not isomorphisms in
general (even if 𝒜 ⟶ ℬ is surjective).
-/

