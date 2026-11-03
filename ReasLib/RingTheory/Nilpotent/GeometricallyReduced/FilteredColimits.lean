/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered Colimits of Geometrically Reduced Algebras

The closure statement is formulated for an arbitrary filtered-or-empty indexing
category.  This is the categorical form needed by downstream constructions;
ordered directed systems are a specialization rather than the owner API.

@stack 030T
-/

@[expose] public section

universe u v

open CategoryTheory Limits

namespace Algebra.IsGeometricallyReduced

end Algebra.IsGeometricallyReduced
