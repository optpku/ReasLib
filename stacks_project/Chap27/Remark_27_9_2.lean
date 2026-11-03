/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Tensor.Comparison
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Proj.AssociatedModule

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.TensorCounterexample

variable (k : Type u) [Field k]

/-- The weighted polynomial ring `k[x, y, z]`, with variables indexed by `Fin 3`. -/
abbrev PolynomialRing :=
  MvPolynomial (Fin 3) k

/-- The weight function assigning degrees `1`, `2`, and `3` to `x`, `y`, and `z`. -/
def weight (i : Fin 3) : ℕ :=
  i.val + 1

/-- The weighted homogeneous grading on `k[x, y, z]`. -/
abbrev grading : ℕ → Submodule k (PolynomialRing k) :=
  MvPolynomial.weightedHomogeneousSubmodule k weight

/-- The canonical graded-ring structure on the weighted polynomial grading. -/
noncomputable instance instGradedRingGrading : GradedRing (grading k) :=
  MvPolynomial.weightedGradedAlgebra k weight

/-- The weighted grading extended by zero from natural to integer degrees. -/
abbrev integerGrading : ℤ → Submodule ℤ (PolynomialRing k) :=
  DirectSum.Decomposition.natToIntGrading
    (fun n ↦ (grading k n).restrictScalars ℤ)

/-- The shift `S(d)`, whose degree-`n` piece is the original degree-`n + d` piece. -/
abbrev shifted (d : ℤ) : ℤ → Submodule ℤ (PolynomialRing k) :=
  GradedModule.shiftGrading (integerGrading k) d

end AlgebraicGeometry.Proj.TensorCounterexample
