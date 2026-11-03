/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.AutEmbedding
public import ReasLib.CategoryTheory.Functor.AutTopology
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.PreGaloisCategory

universe u v w

/- Lemma 58.3.1: natural automorphisms form a closed subgroup of the product
of objectwise automorphism groups with pointwise topology; finite fibers give
a profinite group. -/

#check
  (CategoryTheory.PreGaloisCategory.autEmbedding_isClosedEmbedding :
    ∀ {C : Type u} [Category.{v} C] (F : C ⥤ FintypeCat.{w}),
      Topology.IsClosedEmbedding (CategoryTheory.PreGaloisCategory.autEmbedding F))

section FiniteFibers

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
  [∀ object : C, Finite (F.obj object)]

end FiniteFibers
