/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Comparison.At
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial base change for canonical module RHom

This leaf owns the two-variable comparison
`E(RHom_A(K, L)) ⟶ RHom_B(E(K), E(L))`.  Its inputs expose the two independent coherence
requirements: a natural tensor comparison for `E`, and coherent bifunctor comparisons between
canonical `RHom` and selected internal Homs on both sides.  Objectwise model isomorphisms alone do
not suffice to define this natural transformation.

The module facade is same-universe, matching the current standard-universe canonical `RHom`
convenience API.  The underlying categorical owner in `PullbackComparison.Natural` is fully
universe-polymorphic.  Its ordinary comparison path uses the left-ordered, braiding-free
transpose; source-order consumers can still import the generic `Bifunctor` owner explicitly.

@stack 08I4
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

section Comparison

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} B))]

end Comparison

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange
