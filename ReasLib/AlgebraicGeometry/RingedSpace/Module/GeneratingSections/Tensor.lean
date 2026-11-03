/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.Algebra.Module.TensorProduct.Generators
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generating sections of tensor products

This file separates the algebraic spanning lemma, the compatibility of tensor sections with
germs, and the resulting family of global generators.  The construction uses the canonical
tensor product and stalk comparison for module sheaves on a ringed space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open TopCat TopCat.Presheaf TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Tensor.Stalk

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end AlgebraicGeometry.RingedSpace.Tensor.Stalk

namespace SheafOfModules.GeneratingSections

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {F G : X.Modules}

end SheafOfModules.GeneratingSections

namespace SheafOfModules.IsGloballyGenerated

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end SheafOfModules.IsGloballyGenerated

namespace SheafOfModules.IsGeneratedBy

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end SheafOfModules.IsGeneratedBy

namespace SheafOfModules.IsFiniteGloballyGenerated

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

end SheafOfModules.IsFiniteGloballyGenerated
