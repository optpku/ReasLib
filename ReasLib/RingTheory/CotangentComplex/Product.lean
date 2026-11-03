/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Functoriality
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.HomologicalComplex.Restriction
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory

/-!
# Product comparison of André-Quillen cotangent complexes

For ring maps `A → B` and `A → C`, the canonical comparison
`L_{B × C / A} ⟶ L_{B/A} ⊕ L_{C/A}` in `D(B × C)` is obtained from the
two functoriality maps along the product projections.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open ComplexShape

noncomputable section

universe u

namespace Algebra.CotangentComplex

end Algebra.CotangentComplex
