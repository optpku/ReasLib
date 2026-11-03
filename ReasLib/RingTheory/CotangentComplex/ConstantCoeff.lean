/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.RingTheory.CotangentComplex.Basic

/-!
# Cotangent complex of evaluation at zero on a polynomial ring

The cotangent complex of evaluation at zero is isomorphic in the derived category
to the conormal module of the variable ideal placed in cohomological degree `-1`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra

universe u

noncomputable section

namespace Algebra.CotangentComplex

variable {R : Type u} [CommRing R] {σ : Type u}

end Algebra.CotangentComplex

end
