/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Quotient.Sequential
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.AdicComparison
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation.Stabilization
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ModuleCat.SupportedOn Opposite

noncomputable section

universe u

namespace Ideal.LocalCohomology.AlgebraizationSituation

variable {A : Type u} [CommRing A]

/-- The source-facing name for the exact ideal-power quotient system. -/
noncomputable abbrev adicQuotientSystem
    (I : Ideal A) (M : ModuleCat.{u} A) :
    SequentialInverseSystem (ModuleCat.{u} A) :=
  Ideal.PowerQuotient.system I M

end Ideal.LocalCohomology.AlgebraizationSituation

/- Lemma 52.10.7 -/

/- Lemma 52.10.7 (1) -/

/- Lemma 52.10.7 (2) -/

/- Lemma 52.10.7 (3) -/

/- Lemma 52.10.7 (4) -/

/- Lemma 52.10.7 (5) -/

/- Lemma 52.10.7 (6) -/

/- Lemma 52.10.7 (7) -/

end
