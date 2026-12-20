/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral graded pieces of standard projective space

This leaf owns the integer-indexed homogeneous pieces of the standard
polynomial grading used for projective space. Negative degrees are represented
by the zero submodule, which is the form needed by projective-space twist
cohomology statements.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace ProjectiveSpace

/-- The integer degree-`d` homogeneous piece of the standard polynomial grading; negative
degrees are represented by the zero submodule. This is the projective-space specialization of
the generic natural-to-integer grading extension. -/
@[stacks 01XT "integer homogeneous pieces used by projective-space cohomology"]
abbrev gradedPiece
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    Submodule R (MvPolynomial (Fin (n + 1)) R) :=
  DirectSum.Decomposition.natToIntGrading (grading R n) d

/-- The `R`-linear dual of the graded piece appearing in top cohomology of the twist by degree
`d`. -/
@[stacks 01XT "projective-space top-cohomology dual piece"]
abbrev topCohomologyDual
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :=
  gradedPiece R n (-((n : ℤ) + 1) - d) →ₗ[R] R

end ProjectiveSpace
end AlgebraicGeometry
