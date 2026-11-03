/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Associated
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Monoidal
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage.Tensor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.SmallSections
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Affine
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Pushforward algebras and affine tensor comparisons

A symmetric monoidal functor sends a quasi-coherent pushforward of a structure
module to an algebra on its original underlying module. For an affine source,
coordinate multiplication defines its coordinate-ring action and the canonical
comparison from scalar extension to evaluation of associated modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite
open FiberedCategoryOver.Groupoids

open scoped Bicategory TensorProduct ChangeOfRings

noncomputable section

-- Public constructions retain private component formulas.
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

variable {S : Scheme.{u}} {X : GroupoidsOver S} 
variable {B : Type u} [CommRing B]

end AlgebraicGeometry.GroupoidsOver.QCoh

