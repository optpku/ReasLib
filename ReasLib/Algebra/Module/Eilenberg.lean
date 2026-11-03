/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Eilenberg absorption for infinite free modules

This leaf records Eilenberg's absorption lemma in both retract and direct-summand form, together
with its free-complement consequence for projective modules.

@stack 0GVF
@stack 0GVG
-/

@[expose] public section

universe u v w x

namespace Module.Free

variable {R : Type u} [Ring R]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {Q : Type w} [AddCommMonoid Q] [Module R Q]
variable {F : Type x} [AddCommMonoid F] [Module R F] [Module.Free R F]

-- Proof strategy: split `F` as the image of the retract `P` plus `LinearMap.ker s`, then choose
-- an infinite basis of `F` and reindex it by an infinite-cardinal absorption equivalence so one
-- additional copy of the retract is absorbed by `F`.

-- Proof strategy: transport the first-factor inclusion and projection of `P × Q` through `e` to
-- exhibit `P` as a retract of `F`, then apply `prod_equiv_self_of_retract`.

end Module.Free

namespace Module.Projective

variable {R : Type u} [Ring R]
variable {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]

-- Proof strategy: realize projective `P` as a retract of a free module, enlarge that module to an
-- infinite free stabilization, and apply Eilenberg absorption; transport the free structure back
-- along the resulting linear equivalence `P × F ≃ₗ[R] F`.

end Module.Projective
