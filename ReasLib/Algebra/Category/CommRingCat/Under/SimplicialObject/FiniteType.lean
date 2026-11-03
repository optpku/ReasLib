/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.SimplicialObject.Augmentation
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.RingTheory.FiniteType

/-!
# Finite type of the next term of a coskeletal simplicial algebra

A coskeletal simplicial algebra with a trivial Kan augmentation and finite-type terms
through the coskeletal degree has a finite-type term in the next degree.
-/

@[expose] public section

open CategoryTheory
open Opposite
open SimplicialObject
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace CommRingCat.Under

end CommRingCat.Under
