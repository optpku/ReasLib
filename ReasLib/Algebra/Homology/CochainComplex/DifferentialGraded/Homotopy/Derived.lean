/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Additive
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.QuasiIso

/-!
# Derived localization of enriched cochain homotopy categories

This leaf composes the enriched-to-ordinary homotopy comparison with Mathlib's derived
localization.  The quasi-isomorphism system itself is owned by `Homotopy.QuasiIso`.
-/

@[expose] public section

noncomputable section

universe r u v w

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {A : Type u} [Category.{v} A] [Abelian A] [Linear R A]
variable [HasDerivedCategory.{w} A]

end CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{w} A]

end CategoryTheory.CochainComplex.Enriched
