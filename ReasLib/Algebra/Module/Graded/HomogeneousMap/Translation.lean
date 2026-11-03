/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.HomogeneousMap
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of translated homogeneous maps

This leaf specializes the degree-function API to additive degree translations.  It owns only the
transport needed to turn `(i + n) + m` into `i + (n + m)`; component, kernel, range, and quotient
constructions remain in their respective leaves.
-/

@[expose] public section

noncomputable section

universe i u v w x y z

namespace GradedModule.HomogeneousMap

variable {ι : Type i} [AddSemigroup ι]
variable {R : Type u} [Semiring R]
variable {M : Type x} [AddCommMonoid M] [Module R M]
variable {N : Type y} [AddCommMonoid N] [Module R N]
variable {P : Type z} [AddCommMonoid P] [Module R P]
variable {S : Type v} [Semiring S]
variable [Module S M] [Module S N] [SMulCommClass S R N]
variable [Module S P] [SMulCommClass S R P]

end GradedModule.HomogeneousMap

namespace GradedModule.HomogeneousMap

variable {ι : Type i} [AddMonoid ι]
variable {R : Type u} [Semiring R]
variable {N : Type y} [AddCommMonoid N] [Module R N]
variable {S : Type v} [Semiring S] [Module S N] [SMulCommClass S R N]

end GradedModule.HomogeneousMap

namespace GradedModule.HomogeneousMap

variable {ι : Type i} [AddMonoid ι]
variable {R : Type u} [Semiring R]
variable {M : Type x} [AddCommMonoid M] [Module R M]
variable {N : Type y} [AddCommMonoid N] [Module R N]
variable {P : Type z} [AddCommMonoid P] [Module R P]
variable {S : Type v} [Semiring S]
variable [Module S M] [Module S N] [SMulCommClass S R N]
variable [Module S P] [SMulCommClass S R P]

end GradedModule.HomogeneousMap

end
