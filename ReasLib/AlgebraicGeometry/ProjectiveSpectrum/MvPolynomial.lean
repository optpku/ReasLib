/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.StandardGrading
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Basic.Complex.Basic

/-!
# Projective spectra of multivariable polynomial rings

The degree-zero piece of the standard grading gives the canonical structure morphism from the
projective spectrum of a multivariable polynomial ring to the spectrum of its coefficient ring.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace MvPolynomialProj

end MvPolynomialProj
end AlgebraicGeometry
