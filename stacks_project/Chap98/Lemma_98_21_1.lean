/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import stacks_project.Chap94.Definition_94_12_1_Representable
import StacksCheckRecall

/-!
# Functoriality of categories of lifts

A morphism of categories fibred in groupoids and a commutative square of
algebras induce a functor on categories of lifts, compatible with composition.
-/

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor


open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

universe u

/- Lemma 98.21.1. A commutative square of S-algebras and a connecting fibre
morphism induce the canonical functor on categories of outgoing lifts. -/

