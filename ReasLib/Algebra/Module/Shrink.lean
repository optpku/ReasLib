/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shrinking Linear Maps

This leaf owns the canonical conjugation of a linear map along
`Shrink.linearEquiv`. It keeps the target universe explicit through the
`Small` hypotheses and exposes map, exactness, and kernel transport APIs.
-/

@[expose] public section

universe u v w x z

namespace LinearMap

variable {R : Type u} [Semiring R]
variable {M : Type v} {N : Type w} {P : Type x}
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

/-- Conjugate an `R`-linear map by the canonical equivalences from shrunken modules. -/
@[stacks 00OF "shrunken linear map"]
noncomputable def shrink [Small.{z} M] [Small.{z} N] (f : M →ₗ[R] N) :
    Shrink.{z} M →ₗ[R] Shrink.{z} N :=
  LinearEquiv.arrowCongrAddEquiv
    (Shrink.linearEquiv R M).symm
    (Shrink.linearEquiv R N).symm f

end LinearMap
