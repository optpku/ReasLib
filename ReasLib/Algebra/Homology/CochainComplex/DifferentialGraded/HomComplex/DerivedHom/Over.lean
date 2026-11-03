/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor

/-!
# Derived morphisms represented by explicit-base-ring Hom cohomology

This leaf records the canonical map from cohomology of the `R`-linear enriched Hom complex to
shifted morphisms in the derived category.  K-injective computation and simultaneous derived-Hom
models are separate consumers of this map.
-/

@[expose] public section

noncomputable section

universe r u v w

open CategoryTheory
open ComplexShape HomotopyCategory
open CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

end CategoryTheory.CochainComplex.Enriched.Over.RHom
