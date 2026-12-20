/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import ReasLib.AlgebraicTopology.SimplicialSet.Objwise
public import ReasLib.CategoryTheory.Functor.IndexedProduct.Op.HomFamily
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019V

# Simplicial-set cotensors of cosimplicial objects

This file owns the existence predicates, degreewise cotensor, its structure maps, and the
universal extensionality API for maps into it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u e d

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

/-- `HasCotensor U V` records exactly the degreewise products used by the cotensor of the
fixed cosimplicial object `V` by the fixed simplicial set `U`. -/
@[stacks 019V "fixed-object cosimplicial cotensor"]
abbrev HasCotensor (U : SSet.{w}) (V : CosimplicialObject C) : Prop :=
  Functor.HasIndexedProd.Op U V

/-- `V.HasCotensorsOf` records that the fixed cosimplicial object `V` can be cotensored by
every simplicial set. It is the fixed-object counterpart of `HasCotensors U C`. -/
@[stacks 019V "fixed-object cosimplicial cotensors"]
abbrev HasCotensorsOf (V : CosimplicialObject C) : Prop :=
  Functor.HasIndexedPowers.Op.{0, w, 0, v, u} V

/-- `HasCotensors U C` says that cotensoring by `U` is defined for every cosimplicial
object in `C`. -/
@[stacks 019V "fixed-index cosimplicial cotensors"]
abbrev HasCotensors (U : SSet.{w}) (C : Type u) [Category.{v} C] : Prop :=
  Functor.HasIndexedProds.Op U C

namespace HasCotensors

end HasCotensors

/-- `HasCotensors.OfIndex K C` records cotensors by every simplicial set in the image of `K`,
uniformly in the cosimplicial object. -/
@[stacks 019V "cotensors along an indexing functor"]
abbrev HasCotensors.OfIndex {D : Type d} [Category.{e} D]
    (K : D ⥤ SSet.{w}) (C : Type u) [Category.{v} C] : Prop :=
  Functor.HasIndexedProds.Op.OfIndex K C

namespace HasCotensors.OfIndex

end HasCotensors.OfIndex

section Cotensor

variable (U : SSet.{w}) (V : CosimplicialObject C)
variable [HasCotensor U V]

end Cotensor

end CategoryTheory.CosimplicialObject
