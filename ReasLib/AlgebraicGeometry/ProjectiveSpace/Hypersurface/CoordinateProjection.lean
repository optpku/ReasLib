/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface.FieldPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Nonconstant
import Mathlib.Tactic.CrossRefAttribute

/-!
# A common-zero condition for coordinate projection

For polynomials `G` and `H` in four variables over a field, `NoCommonZero G H`
expresses that their zero loci and those of the first two coordinate variables
have empty intersection in projective three-space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum
open Scheme.Hom
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

/-- The forms `MvPolynomial.X 0`, `MvPolynomial.X 1`, `G`, and `H` have no common
zeros in `P^3_k`. -/
def NoCommonZero {k : Type u} [Field k] (G H : MvPolynomial (Fin 4) k) : Prop :=
  ProjectiveSpectrum.zeroLocus (ProjectiveSpace.grading k 3)
      ({MvPolynomial.X 0, MvPolynomial.X 1, G, H} :
        Set (MvPolynomial (Fin 4) k)) = ∅

/-- `NoCommonZero G H` means the projective zero locus of
`{MvPolynomial.X 0, MvPolynomial.X 1, G, H}` in `P^3_k` is empty. -/
theorem NoCommonZero_iff {k : Type u} [Field k] (G H : MvPolynomial (Fin 4) k) :
    NoCommonZero G H ↔
      ProjectiveSpectrum.zeroLocus (ProjectiveSpace.grading k 3)
          ({MvPolynomial.X 0, MvPolynomial.X 1, G, H} :
            Set (MvPolynomial (Fin 4) k)) = ∅ := Iff.rfl

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
