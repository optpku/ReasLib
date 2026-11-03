/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface.Cohomology

/-!
# Structure-sheaf cohomology of a projective hypersurface

For every homogeneous form `F`, cohomology of `O_{V₊(F)}` vanishes in degrees `q`
with `0 < q` and `n ≤ q`, and agrees with cohomology of its pushforward to projective
space. Intermediate-degree vanishing and the cokernel and top-degree identifications
below are conditional consequences for a nonzerodivisor `F`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpace.Hypersurface
open scoped AlgebraicGeometry

universe u

section

variable {A : Type u} [CommRing A] (n d : ℕ)
variable (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ ProjectiveSpace.grading A n d)
variable (q : ℕ)

/- Exercise 111.42.8: for an arbitrary homogeneous form `F`, structure-sheaf cohomology
of the closed subscheme `V₊(F)` vanishes in degrees `q` with `0 < q` and `n ≤ q`. -/

/- Exercise 111.42.8 (1): for an arbitrary homogeneous form `F`, cohomology of the
structure sheaf agrees with cohomology of its pushforward to `P^n_A`. -/

/- Exercise 111.42.8 (2): conditional intermediate-degree vanishing when `F` is a
nonzerodivisor, `0 < n`, `0 < q`, and `q + 1 < n`. -/

/- Exercise 111.42.8 (3): conditional degree-zero cokernel description when `F` is a
nonzerodivisor and `2 ≤ n`. -/

/- Exercise 111.42.8 (4): conditional top-degree identification when `F` is a
nonzerodivisor and `2 ≤ n`. -/

end
