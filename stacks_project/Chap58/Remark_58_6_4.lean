/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap58.Remark_58_6_4_GaloisAction

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.GeometricPoint

universe u

noncomputable section

/- Remark 58.6.4 (1): in the situation of Lemma 58.6.3, `Gal(Ksep/K) ≃* Gal(Kbar/K)` by
unique extension from the separable closure to the algebraic closure. -/

/- Remark 58.6.4 (2): an automorphism acts on a geometric fiber by precomposition with the
corresponding morphism of spectra. -/

/- Remark 58.6.4 (3): the action satisfies `(σ * τ) • ybar = σ • (τ • ybar)`. -/

/- Remark 58.6.4 (4): the action is functorial in the finite étale scheme. -/

/- Remark 58.6.4 (5): the action induces the homomorphism `Aut(Kbar/K) → Aut(F_xbar)`. -/

/- Remark 58.6.4 (6): after transporting along the closure equivalence, the induced
homomorphism agrees with the canonical separable-closure comparison. -/

end
