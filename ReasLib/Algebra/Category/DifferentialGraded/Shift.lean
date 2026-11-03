/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Closed
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifts compatible with differential graded enrichment

An ordinary shift on the category of closed degree-zero morphisms does not by itself remember
how homogeneous morphisms transform.  `ShiftCompatibility` records that missing enriched data:
degree `k + n` morphisms into `Y` are identified with degree `k` morphisms into `Y⟦n⟧`, and the
identification respects the differential and composition.  This is the degreewise form of the
Hom-complex shift axiom used in the construction of connecting morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace DifferentialGradedCategory

open scoped DifferentialGradedCategory

namespace ShiftCompatibility

variable {R : Type u} [CommRing R]
variable {A : Type v} [D : DifferentialGradedCategory.{u, v, w} R A]

end ShiftCompatibility

end DifferentialGradedCategory
