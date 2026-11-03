/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.FormallyEtale
public import ReasLib.Algebra.Module.DifferentialOperator.BaseChange
import StacksCheckRecall

@[expose] public section

universe u

open scoped TensorProduct

variable {R S S' : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']

section FormallyEtale

variable {M N : Type u}
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [Algebra.FormallyEtale S S']

/-
Remark 51.19.4: Lemmas 51.19.1 and 51.19.3 can be upgraded from derivations to
higher-order differential operators using formally étale extension and
finite-order composition, as in Algebra, Lemma 10.150.8 and Remark 10.150.9.
The following checks record these algebraic ingredients, not a new theorem
about local or scheme cohomology. The source postpones stating and proving
a precise higher-order cohomology lemma until it is needed.
-/

end FormallyEtale

section Composition

variable {M₁ M₂ M₃ : Type u}
variable [AddCommGroup M₁] [Module S M₁] [Module R M₁] [IsScalarTower R S M₁]
variable [AddCommGroup M₂] [Module S M₂] [Module R M₂] [IsScalarTower R S M₂]
variable [AddCommGroup M₃] [Module S M₃] [Module R M₃] [IsScalarTower R S M₃]

end Composition
