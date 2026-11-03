/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.LocalizedModule.Submodule
public import ReasLib.LinearAlgebra.QuotientByIdeal

@[expose] public section

/-!
# Basic Nakayama criteria

This leaf owns the quotient-map, submodule, and Jacobson/nilpotent forms of
Nakayama's lemma.  Localization criteria live in the sibling
`ReasLib.RingTheory.Ideal.Nakayama.Localization` leaf.
-/

universe u v w

open scoped Pointwise

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end LinearMap

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module

namespace Submodule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Submodule
