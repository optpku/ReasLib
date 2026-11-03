/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Replacement

/-!
# K-injective localization over an explicit base ring

The K-injective resolution model is independent of the scalar presentation of a cochain complex,
but its homotopy category remembers the chosen `R`-linear enrichment.  This leaf exposes that
model and its localization once, for arbitrary commutative `R`.
-/

@[expose] public section

noncomputable section

universe r u v w g

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.KInjective

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

end CategoryTheory.CochainComplex.Enriched.Over.KInjective
