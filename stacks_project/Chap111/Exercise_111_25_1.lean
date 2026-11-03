/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FittingIdeal.LocallyFree
import StacksCheckRecall

@[expose] public section

universe u v w

open scoped FittingIdeal

/- Exercise 111.25.1 (1): let `R` be a commutative ring and `M` a finite `R`-module. A
presentation `⨁_{j ∈ J} R ⟶ R^{⊕ n} ⟶ M ⟶ 0` is given by generators
`x₁, …, xₙ` of `M` (the images of the standard basis under a surjection
`π : (Fin n → R) →ₗ[R] M`) and an `n × J` matrix `A` whose columns generate
`LinearMap.ker π`. The ideal of `(n - k) × (n - k)` minors of `A` is
independent of the presentation, and is the `k`th Fitting ideal
`Fit[R]_(k)(M)`. -/

#check (presentationFittingIdeal :
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (_ : ℕ) {n : ℕ}, ((Fin n → R) →ₗ[R] M) → Ideal R)

#check (fittingIdeal :
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
    ℕ → Ideal R)

/- Exercise 111.25.1 (2): Fitting ideals are nested:
`Fit[R]_(0)(M) ≤ Fit[R]_(1)(M) ≤ Fit[R]_(2)(M) ≤ ⋯`. -/

/- Exercise 111.25.1 (3): `M` is locally free of rank `r` if and only if
`Fit_{r - 1}(M) = 0` and `Fit_r(M) = R`, with the case `r = 0` using
`precedingFittingIdeal R M 0 = ⊥`, not truncated natural subtraction. -/

