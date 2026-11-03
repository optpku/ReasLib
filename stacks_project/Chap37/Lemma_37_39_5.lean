/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.FiniteTypeFactorization
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

/- Lemma 37.39.5: for a finite-type morphism of Noetherian schemes and a local
`𝒪_{S,s}`-algebra map `σ : 𝒪_{T,t} → Ô_{S,s}`, every positive order admits a pointed
finite-type morphism to `(T, t)` through which `σ` factors, and every other local
`𝒪_{S,s}`-algebra map factoring through the same stalk map agrees with `σ` modulo
`m_s ^ N`. -/

