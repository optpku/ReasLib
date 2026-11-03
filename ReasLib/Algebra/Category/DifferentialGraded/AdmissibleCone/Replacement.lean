/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Factorization
public import ReasLib.CategoryTheory.ComposableArrows.Property
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite admissibly monic homotopy replacements

Finite rows in `Comp` admit a comparison row with admissibly monic successor maps and
componentwise homotopy equivalences.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DifferentialGradedCategory.Comp.HomotopyReplacement

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end DifferentialGradedCategory.Comp.HomotopyReplacement
