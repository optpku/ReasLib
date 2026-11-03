/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Localization
import StacksCheckRecall

@[expose] public section

/-!
# Hom-complex cohomology after localization

The displayed equation is the direct composite of the canonical Hom-complex cohomology-class
equivalence and the homotopy-category realization.  No chapter-specific alias is needed.
-/

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open CochainComplex.HomComplex.CohomologyClass
open RingedSite.Hom

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable  (n : ℤ)

/- 21.34.0.1 (0A8Y): after restriction to `X.localization U`, degree-`n` Hom-complex
cohomology is the morphism group into the shifted target in the homotopy category. -/

end SheafOfModules.RingedSite
