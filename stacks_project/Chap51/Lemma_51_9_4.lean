/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.Algebra.Homology.LocalCohomology
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.LocalCohomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
open scoped ENat

noncomputable section

universe u

variable (A M : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [AddCommGroup M] [Module A M] [Module.Finite A M]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

variable (ω : DerivedCategory (ModuleCat.{u} A))

variable (i : ℤ) (n : ℕ) (p : PrimeSpectrum A)

/- Lemma 51.9.4 (1): finiteness of the negatively indexed Ext modules, expressed through the
canonical closed comparison. -/

/- Lemma 51.9.4 (2): the degree bounds use cohomological degree `-i`, so the canonical
 signed inequalities `-(d : ℤ) ≤ -i ≤ 0` are the source inequalities `0 ≤ i ≤ d`. -/

/- Lemma 51.9.4 (3): the support-dimension bound includes the zero-module bottom case and is
 written for the canonical signed cohomological degree `-i`. -/

/- Lemma 51.9.4 (4): depth is the infimum of the nonzero negatively indexed Ext degrees. -/

/- Lemma 51.9.4 (5): localized depth detects membership in the support of the initial Ext
degrees. -/

/- Lemma 51.9.4 (6): the annihilator of each Ext module equals that of the corresponding local
cohomology module. -/

