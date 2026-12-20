/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear projectors

This leaf collects the small linear-algebra API shared by constructions that
represent a summand as the range of an idempotent endomorphism.  Mathlib owns
the underlying projection and projective-module notions; this file records
the ideal-multiple and intertwining consequences used by quotient arguments.
@stack 0BC5
-/

@[expose] public section

universe u v w

namespace LinearMap

section Split

variable {R : Type u} [Semiring R]
variable {P : Type v} [AddCommMonoid P] [Module R P]
variable {F : Type w} [AddCommMonoid F] [Module R F]

end Split

section IdempotencyDefect

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- The failure of an endomorphism to be idempotent. -/
@[stacks 07LV "idempotency defect"]
def idempotencyDefect (p : Module.End R M) : Module.End R M :=
  p.comp p - p

end IdempotencyDefect

section IdealMultiples

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end IdealMultiples

end LinearMap

namespace Module.Projective

section IdempotentRange

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end IdempotentRange

end Module.Projective
