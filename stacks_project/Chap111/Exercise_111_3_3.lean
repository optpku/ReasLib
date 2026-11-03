/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.AbelianGroups
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v w

/- Exercise 111.3.3: `FilteredObject AddCommGrpCat` is additive and has kernels and cokernels,
and is not the category of filtered k-vector spaces of Exercise 111.3.1 nor the category of
finitely generated torsion-free modules of Exercise 111.3.2. -/

#check (CategoryTheory.FilteredObject.instPreadditive :
  Preadditive (FilteredObject AddCommGrpCat.{u}))

#check (CategoryTheory.FilteredObject.instHasBinaryBiproducts :
  HasBinaryBiproducts (FilteredObject AddCommGrpCat.{u}))

