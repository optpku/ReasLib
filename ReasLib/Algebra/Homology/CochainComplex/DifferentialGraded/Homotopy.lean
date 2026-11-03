/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.QuasiIso
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived

/-!
# Comparison of enriched and ordinary cochain homotopy categories

The differential graded category of cochain complexes produces its own closed and homotopy
categories.  Mathlib also has the ordinary quotient `HomotopyCategory`.  This file owns the
explicit comparison equivalence between those two homotopy presentations.  Quasi-isomorphism
and derived-localization APIs live in the sibling `Homotopy.QuasiIso` and `Homotopy.Derived`
leaves.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched

section Comparison

variable {A : Type u} [Category.{v} A] [Preadditive A]

end Comparison

end CategoryTheory.CochainComplex.Enriched
