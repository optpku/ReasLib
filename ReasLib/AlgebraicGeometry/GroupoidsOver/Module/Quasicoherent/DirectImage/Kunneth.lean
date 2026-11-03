/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage.Adjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage.Tensor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.PullbackCoherence
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.SmallSections
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange

/-! # Quasi-coherent Kunneth comparison -/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Adjunction
open AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids
open SheafOfModules.RingedSite
open scoped Bicategory
noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver.QCoh
variable {S : Scheme.{u}}

variable {X Y Z : GroupoidsOver S}

variable (a : Y ⟶ X) (b : Z ⟶ X)

end AlgebraicGeometry.GroupoidsOver.QCoh
