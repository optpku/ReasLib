/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Basic
public import ReasLib.Algebra.PolynomialSite
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Cotangent complexes of polynomial algebras

For a polynomial algebra, the cotangent complex is concentrated in degree zero,
where it agrees with the module of Kähler differentials.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra

universe u

namespace Algebra.CotangentComplex

section

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsPolynomial A B]

end

end Algebra.CotangentComplex
