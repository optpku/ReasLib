/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso

/-!
# Quasi-isomorphisms for enriched cochain homotopy categories

This leaf transports Mathlib's canonical cochain quasi-isomorphisms across the enriched-to-ordinary
homotopy comparison.  Its calculus and saturation facts are reusable without importing the
derived-category comparison itself.
-/

@[expose] public section

noncomputable section

universe r u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {A : Type u} [Category.{v} A] [Abelian A] [Linear R A]

namespace QuasiIso

end QuasiIso

end CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace QuasiIso

end QuasiIso

end CategoryTheory.CochainComplex.Enriched
