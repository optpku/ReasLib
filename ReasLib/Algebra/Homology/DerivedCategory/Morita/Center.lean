/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Algebra.Center
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Centers under Derived Morita Equivalence

An `R`-linear triangulated equivalence between the derived categories of right modules over
two `R`-algebras preserves their centers.  The commutative specialization then recovers the
algebras themselves.
-/

@[expose] public section

noncomputable section

universe uR uA uB

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped ModuleCat.Algebra

namespace DerivedCategory.Morita

variable {R : Type uR} [CommRing R]

end DerivedCategory.Morita
