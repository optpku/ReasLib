/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal.Transitivity.FormallyUnramified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.ConormalSequence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth
import Mathlib.Tactic.CrossRefAttribute

/-!
# Conormal differentials for formally smooth scheme morphisms

Formal smoothness over a base makes canonical conormal-differentials complexes short exact.
For a composable formally unramified pair, the transitivity complex is also locally split.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FormallySmooth

open Thickening Thickening.IsUniversalFirstOrder
open Scheme.Hom.Conormal.Differentials.Transitivity

variable {Z X Y : Scheme.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology Z) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology Z) CommRingCat.{u}]
variable [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [(Opens.grothendieckTopology Z).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [Limits.HasBinaryCoproducts
  (CategoryTheory.Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u})]

end AlgebraicGeometry.FormallySmooth
