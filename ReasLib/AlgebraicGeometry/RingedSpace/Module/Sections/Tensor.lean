/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of module sections

This leaf owns the pure tensor of two global sections of module sheaves on a
ringed space. It is independent of invertibility, tensor powers, and any
chosen projective-spectrum presentation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The section values come from the generic pointwise tensor construction. Its residual `sorryAx`
is inherited from the Prop-valued monoidal-localization closure witness; this global construction
also carries the Prop-valued restriction-compatibility proof above. -/

end AlgebraicGeometry.RingedSpace
