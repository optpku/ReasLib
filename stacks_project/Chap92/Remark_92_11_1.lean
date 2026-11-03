/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteVanishing
public import ReasLib.RingTheory.CotangentComplex.Comparison
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison
public import ReasLib.RingTheory.CotangentComplex.PolynomialSite
import StacksCheckRecall

/-!
# Kernel vanishing and naive cotangent comparisons on `C_{B/A}`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Algebra Algebra.PolynomialSite
open Algebra.CotangentComplex Algebra.NaiveCotangent
open CommAlgCat.Over.Polynomial CommAlgCat.Over.Polynomial.Site
open CommRingCat.Under.CotangentComplex Site
open CommRingCat.Under.FreeAlgebra
open DerivedCategory.TStructure
open scoped CategoryTheory

noncomputable section

universe u q q'

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

section AbelianGroups

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q'} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})]

/- Remark 92.11.1 (1). The derived lower shriek of the kernel presheaf vanishes. -/

end AbelianGroups

section Modules

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

/- Remark 92.11.1 (2). Degree-zero homology of the conormal presheaf vanishes. -/

/- Remark 92.11.1 (3). Degree-one homology of the conormal presheaf vanishes. -/

end Modules
end Algebra.PolynomialSite

/- Remark 92.11.1. The standard-resolution comparison is a quasi-isomorphism. -/

/- Remark 92.11.1.1. The comparison map to the cotangent complex. -/

/- Remark 92.11.1.2. The truncated comparison map. -/

/- Remark 92.11.1. The truncated evaluation isomorphism. -/

/- Remark 92.11.1. The cotangent complex is computed by the differential presheaf. -/

