/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.Cohomology
import StacksCheckRecall

/-!
# Lemma 84.8.3

For an algebraic space `X` over a scheme `S`, with
`a_X : Sh((Spaces/X)_ph) ⟶ Sh(X_étale)`, étale cohomology of a torsion abelian
sheaf `F` (resp. `K ∈ D⁺(X_étale)` with torsion cohomology sheaves) agrees with
ph cohomology of `a_X⁻¹ F` (resp. `a_X⁻¹ K`). If `A` is a torsion abelian group,
then `H^q_étale(X, underline{A}) = H^q_ph(X, underline{A})`.
-/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PhComparison
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf
open CategoryTheory.Functor.RightDerived

universe u

/- Lemma 84.8.3 (1): étale and ph cohomology agree for locally torsion abelian sheaves. -/

/- Lemma 84.8.3 (2): étale and ph hypercohomology agree for bounded-below complexes
with torsion cohomology sheaves. -/

/- Lemma 84.8.3 (3): étale and ph cohomology agree for constant torsion coefficients. -/

