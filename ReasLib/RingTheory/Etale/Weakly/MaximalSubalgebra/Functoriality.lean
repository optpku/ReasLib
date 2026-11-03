/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import ReasLib.RingTheory.Etale.Weakly.Field.Consequences
public import ReasLib.RingTheory.Etale.Weakly.MaximalSubalgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of the maximal weakly etale subalgebra

Over a field, the maximal weakly etale subalgebra is functorial, preserves filtered colimits,
ignores nilpotents, and commutes with finite products.

@stack 0CKT
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace Subalgebra.maximalWeaklyEtale

variable {K : Type u} [Field K]
variable {A' : Type v} [CommRing A'] [Algebra K A']
variable {A : Type w} [CommRing A] [Algebra K A]

section Functor

variable {X Y Z : CommAlgCat.{v} K}

end Functor

end Subalgebra.maximalWeaklyEtale
