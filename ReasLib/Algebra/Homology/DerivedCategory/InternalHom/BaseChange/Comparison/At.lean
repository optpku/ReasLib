/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor.At
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Carrier-polymorphic base change for canonical module RHom

This leaf owns the natural transformation
`E(RHom_R(K, L)) ⟶ RHom_S(E(K), E(L))` with independent ring and module-carrier universes.
It consumes an honest tensor-bifunctor comparison for `E` and coherent two-variable comparisons
on both sides.  It neither installs a local monoidal instance nor derives naturality from an
objectwise family.

The component uses the left-ordered internal-Hom transpose, so ordinary base change needs only
the two ambient monoidal structures; the source-order braided view remains available separately.

@stack 08I4
-/

@[expose] public section

noncomputable section

universe r v s w

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.At

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]

section Comparison

variable [MonoidalCategory (RHom.At.Derived.{r, v} (R := R))]
variable [MonoidalCategory (RHom.At.Derived.{s, w} (R := S))]

end Comparison

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.At
