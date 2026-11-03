/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.DerivedHom.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex

/-!
# Integral compatibility facade for derived Hom comparisons

The canonical function-level and generic `R`-linear APIs live in
`CochainComplex.Enriched.Over.RHom`.  The integral linear-map declarations below retain the
historical `ℤ` module instance used by older clients.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open ComplexShape HomotopyCategory
open DifferentialGradedCategory
open CategoryTheory.CochainComplex.Enriched.Over
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched

variable {C : Type u} [Category.{v} C]

end CategoryTheory.CochainComplex.Enriched
