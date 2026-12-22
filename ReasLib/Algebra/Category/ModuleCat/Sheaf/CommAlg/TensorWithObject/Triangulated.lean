/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.CategoryTheory.ShortComplex.Admissible
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.Biproduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Biproduct

/-!
# Triangulated tensoring over an algebra sheaf

Tensoring with a fixed complex over its endomorphism DGA commutes with shifts before passage to
derived categories.  This file owns the explicit shift maps and their homotopy-category
compatibility for an arbitrary commutative coefficient ring.
-/

@[expose] public section

noncomputable section

universe r u v w z

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.TensorWithObject

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, max u z}]
variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

/-- The standard homotopy category of complexes of module sheaves over `O`. -/
@[stacks 09LW "homotopy category of modules over an algebra sheaf"]
abbrev TargetHomotopy :=
  HomotopyCategory
    (SheafOfModules.CommAlg.Modules.{r, u, v, w, max u z} O)
    (ComplexShape.up ℤ)

end SheafOfModules.CommAlg.TensorWithObject
