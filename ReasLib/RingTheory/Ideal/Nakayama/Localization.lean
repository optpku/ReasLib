/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.LocalizedModule.Finite
public import ReasLib.LinearAlgebra.QuotientByIdeal.Span
public import ReasLib.RingTheory.Ideal.Nakayama.Basic

/-!
# Nakayama localization criteria

This leaf owns the finite-module denominator statement behind localization
away from an element of `S + I`.  The primary interface is `R`-linear and
uses the canonical ideal quotient; quotient-ring span and linear-map forms
are companion views for source-facing and downstream applications.

@stack 0GLX
-/

@[expose] public section

universe u v w

open scoped Pointwise

namespace Submodule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Submodule

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end LinearMap
