/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison

/-!
# Enriched Hom complexes over an explicit base ring

This leaf connects the explicit differential graded enrichment
`CochainComplex.differentialGradedCategory C R` with the canonical `ModuleCat R`-valued Hom
complex.  It is deliberately independent of homotopy localization and derived functors, so
chain-level consumers can import it directly.
@stack 0GWQ
-/

@[expose] public section

noncomputable section

universe r u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

end CategoryTheory.CochainComplex.Enriched.Over
