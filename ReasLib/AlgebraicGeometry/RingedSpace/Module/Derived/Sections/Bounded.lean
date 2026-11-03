/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below derived sections on open subsets

@stack 0717

This leaf specializes the canonical bounded-below right-derived-functor API to evaluation of
module sheaves on an open subset.  Its public surface hides the homotopy localization and
quasi-isomorphism denominator, which are implementation details of the generic owner.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Bounded

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Bounded

end
