/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Curve.HilbertPolynomial
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

noncomputable section

namespace AlgebraicGeometry.ProjectiveSpace

/- Exercise 111.45.5 (1): In Situation 111.45.1, with `2 ≤ n` and `k` algebraically
closed, if `C` is an integral closed subscheme of dimension `1` in `scheme k n` and
`Polynomial.C (d : ℚ) * X + Polynomial.C (e : ℚ)` is the Hilbert polynomial of
`i_* 𝒪_C`, then `e ≤ 1`. -/

/- Exercise 111.45.5 (2): If a hyperplane section of `𝒪(1)` meets `C` in pairwise
distinct closed points and yields a short exact sequence
`0 ⟶ 𝒪_C ⟶ 𝒪_C(1) ⟶ ∐ k_{c_i} ⟶ 0` of modules on `scheme k n`, then the number
of those points equals the leading coefficient `d`. -/

/- Exercise 111.45.5 (3): Twisting the transversal hyperplane-section sequence
induces maps `φ_t : Γ(𝒪_C(t)) ⟶ Γ(∐ k_{c_i})`, and these maps are surjective for
`t ≥ d - 1`. -/

/- Exercise 111.45.5 (4): In the same situation, the constant term of the Hilbert
polynomial satisfies `2 * d - d ^ 2 ≤ e`. -/

end AlgebraicGeometry.ProjectiveSpace
