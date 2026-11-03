/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.FormalSpectrum.WeakIdeal

/-!
# Finite-type inverse systems over weak-ideal quotients

The category `C` of inverse systems `(B_I)` of finite-type `A ⧸ I`-algebras,
indexed by weak ideals of definition of a topological ring `A`, with
transition isomorphisms `B_J ⧸ I B_J ≅ B_I`, is the full subcategory of
`Under (quotStages A)` on `IsFiniteTypeInverseSystem`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.AffineFormalAlgebraicSpace
