/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Pushout
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Left
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-!
# The two homotopy functors of a pushout square

Starting with complexes over `A`, one route extends scalars to `A'` and
then restricts to `R'`. The other restricts to `R` before extending to `R'`.
Both end with localization in the derived category of `R'`-modules.

@stack 065Z
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape
open scoped TensorProduct DerivedTensorWithAlgebra

universe u

namespace CategoryTheory.ModuleCat.Pushout.DerivedExtension

variable {R A R' A' : Type u}
variable [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
variable [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
variable [IsScalarTower R A A'] [IsScalarTower R R' A']
variable [Algebra.IsPushout R R' A A']

add_to_stacks 065Z "aligned derived category for pushout base change" ModuleCat.alignedDerivedCategory

add_to_stacks 065Z "aligned homotopy category for pushout base change" ModuleCat.alignedHomotopyCategory

add_to_stacks 065Z "aligned module category for derived pushout base change" ModuleCat

-- The two edges inducing each scalar functor have distinct citation notes.
add_to_stacks 065Z "extension along the base edge of a pushout square" ModuleCat.extendScalars
run_cmd do
  Mathlib.CrossRef.addTagEntry ``ModuleCat.extendScalars .stacks "065Z"
    "extension along the target edge of a pushout square"
add_to_stacks 065Z "restriction along the algebra edge of a pushout square" ModuleCat.restrictScalars
run_cmd do
  Mathlib.CrossRef.addTagEntry ``ModuleCat.restrictScalars .stacks "065Z"
    "restriction along the target algebra edge of a pushout square"

/-- The homotopy-level route through `A'`. -/
@[stacks 065Z "homotopy-level route through the target algebra"]
noncomputable abbrev algebraHomotopy :
    _root_.ModuleCat.alignedHomotopyCategory A ⥤ _root_.ModuleCat.alignedDerivedCategory R' :=
  (ModuleCat.extendScalars.{u, u, u} (algebraMap A A')).mapHomotopyCategory (up ℤ) ⋙
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R' A')).mapHomotopyCategory (up ℤ) ⋙
      DerivedCategory.Qh

/-- The homotopy-level route through `R`. -/
@[stacks 065Z "homotopy-level route through the base ring"]
noncomputable abbrev baseHomotopy :
    _root_.ModuleCat.alignedHomotopyCategory A ⥤ _root_.ModuleCat.alignedDerivedCategory R' :=
  (ModuleCat.restrictScalars.{u, u, u} (algebraMap R A)).mapHomotopyCategory (up ℤ) ⋙
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomotopyCategory (up ℤ) ⋙
      DerivedCategory.Qh

namespace TensorProduct

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

-- Local instance justification (instance diamond): expose both canonical tensor-factor algebra
-- structures only in the tensor-product pushout facade.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

end TensorProduct

end CategoryTheory.ModuleCat.Pushout.DerivedExtension
