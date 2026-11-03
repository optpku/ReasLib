/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Lifts

/-!
# Functoriality of outgoing lifts over an arbitrary base

The canonical functor on outgoing lift categories is defined for a morphism of
categories fibred in groupoids, a commutative base square and a connecting fibre arrow.
-/

open CategoryTheory CategoryTheory.Functor

open scoped Bicategory

universe u v

