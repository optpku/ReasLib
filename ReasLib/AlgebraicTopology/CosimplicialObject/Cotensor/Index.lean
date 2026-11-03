/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Cotensor.Object
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotensor functoriality in the simplicial-set index

This leaf owns the contravariant index maps, their functorial packaging, and indexed families of
cotensor functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u e d

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

namespace cotensor

section IndexVariable

variable {U W : SSet.{w}} (V : CosimplicialObject C)

variable [V.HasCotensorsOf]

end IndexVariable

section MixedVariable

variable {U W : SSet.{w}} {V Z : CosimplicialObject C}

end MixedVariable

section IndexNaturalTransformation

variable {U W : SSet.{w}}
variable [HasCotensors U C] [HasCotensors W C]

end IndexNaturalTransformation

section OfIndex

variable {D : Type d} [Category.{e} D]
variable (K : D ⥤ SSet.{w}) [HasCotensors.OfIndex K C]

end OfIndex

end cotensor

end CategoryTheory.CosimplicialObject
