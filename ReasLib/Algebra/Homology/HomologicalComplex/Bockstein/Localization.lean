/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Homology.HomologicalComplex.Bockstein
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise

/-!
# Localized Bockstein loci

For an integer-indexed cochain complex, the cycles-lift locus consists of primes containing the
chosen scalar at which cycles modulo its first power lift through the square quotient in every
degree.  Termwise regularity identifies this locus with vanishing of all localized Bockstein
operators.
@stack 0F81
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace HomologicalComplex.Bockstein

variable {A : Type u} [CommRing A]

/-- Extension of an integer-indexed module complex to the localization at a prime. -/
@[stacks 0F81 "localized integer-indexed complex"]
noncomputable abbrev localizedComplex
    (K : CochainComplex (ModuleCat.{max u v} A) ℤ) (p : PrimeSpectrum A) :
    CochainComplex (ModuleCat.{max u v} (Localization.AtPrime p.asIdeal)) ℤ :=
  ((ModuleCat.extendScalars.{u, u, max u v}
      (algebraMap A (Localization.AtPrime p.asIdeal))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K

end HomologicalComplex.Bockstein
