/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# A weighted projective ideal-closure example

The polynomial ring `ℚ[x, y]` with weights two and three exhibits a scheme-theoretic projective
closure which differs from saturation by the irrelevant ideal.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.WeightedProjExample

/-- The weight function assigning degree two to `x` and degree three to `y`. -/
def weight (i : Fin 2) : ℕ :=
  if i = 0 then 2 else 3

/-- The internal `ℤ`-linear grading of `ℚ[x, y]` determined by weights two and three. -/
abbrev grading : ℕ → Submodule ℤ (MvPolynomial (Fin 2) ℚ) :=
  fun n ↦ (MvPolynomial.weightedHomogeneousSubmodule ℚ weight n).restrictScalars ℤ

/-- The weighted polynomial ring carries its canonical internal graded-algebra structure. -/
noncomputable instance instGradedAlgebra : GradedAlgebra grading :=
  -- Local instance justification (defeq pin): scalar restriction must use the canonical
  -- weighted decomposition supplied by `MvPolynomial.weightedGradedAlgebra`.
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ weight) :=
    MvPolynomial.weightedGradedAlgebra ℚ weight
  inferInstance

/-- The degree-two variable in the weighted polynomial ring. -/
abbrev x : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0

/-- The degree-three variable in the weighted polynomial ring. -/
abbrev y : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1

/-- The finite set consisting of the two weighted polynomial variables. -/
noncomputable def generatorSet : Finset (MvPolynomial (Fin 2) ℚ) :=
  {x, y}

/-- The assigned degree of each member of the weighted generating set. -/
def generatorDegree (a : {z // z ∈ generatorSet}) : ℕ :=
  if (a : MvPolynomial (Fin 2) ℚ) = x then 2 else 3

end AlgebraicGeometry.WeightedProjExample
