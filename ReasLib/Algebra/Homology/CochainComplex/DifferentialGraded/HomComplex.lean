/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Cohomology
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded

/-!
# Integral compatibility facade for enriched Hom complexes

The reusable chain-level owner is
`CategoryTheory.CochainComplex.Enriched.Over`, parameterized by a commutative base ring.  This
file preserves the historical integral names and keeps only the controlled strict representative
API that is specific to the old presentation.
@stack 0GWQ
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape HomotopyCategory
open DifferentialGradedCategory
open CategoryTheory.CochainComplex.Enriched.Over
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched

variable {C : Type u} [Category.{v} C]

end CategoryTheory.CochainComplex.Enriched
