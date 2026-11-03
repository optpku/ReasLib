/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.BoundedAbove
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.CategoryTheory.Iso.Explicit
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Models for derived extension of scalars

@stack 064M

K-flat complexes compute derived extension of scalars.  The bounded-above termwise-flat
criterion is exposed separately so downstream code can stay at the model properties it naturally
has, without rebuilding derived-functor instances.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.ModuleCat.DerivedExtension

variable {R S : Type u} [CommRing R] [CommRing S]

namespace BoundedAbove

end BoundedAbove

end CategoryTheory.ModuleCat.DerivedExtension
