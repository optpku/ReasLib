/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Inclusion

/-!
# Local cohomology vanishing at a prime

For a module over a commutative ring and a prime \(p\), `vanishesAtPrime` localizes
the module at \(p\) and tests whether its local cohomology supported at the maximal
ideal of the local ring is zero in the specified degree. This predicate is indexed
by integers and holds automatically in negative degrees.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/-- Vanishing in integer degree `n` of the local cohomology of `M` localized at `p`,
supported at the maximal ideal of the localized ring; negative degrees vanish by convention. -/
def vanishesAtPrime (M : ModuleCat A) (n : ℤ) (p : PrimeSpectrum A) : Prop :=
  0 ≤ n →
    IsZero ((localCohomology
      (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) n.toNat).obj
        (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (LocalizedModule.AtPrime p.asIdeal M)))

end CategoryTheory.DerivedCategory.LocalCohomology
