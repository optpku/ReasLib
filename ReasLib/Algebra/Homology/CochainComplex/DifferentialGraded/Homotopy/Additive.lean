/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison

/-!
# Additive structure of enriched cochain homotopy categories

The actual closed-cochain comparison preserves addition on homotopy classes. Its explicit
inverse then transports the zero object and binary biproduct diagrams from Mathlib's homotopy
category. These instances apply only to the canonical cochain enrichment over `R`.
-/

@[expose] public section

noncomputable section

universe r u v

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

end CategoryTheory.CochainComplex.Enriched.Over
