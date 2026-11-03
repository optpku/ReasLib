/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.LocallyNilpotent.Fiber
import StacksCheckRecall

/-!
@stack 0CEL
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

section

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable {I : Ideal R}
variable [AddCommGroup M] [Module S' M]
variable [Algebra.FiniteType R S] [Algebra.FinitePresentation R S']
variable [Module.FinitePresentation S' M]

/- Lemma 10.128.10 (Critère de platitude par fibres: locally nilpotent case) (1): flatness over
the middle ring follows from flatness of the quotient fiber and of the base module. -/

/- Lemma 10.128.10 (Critère de platitude par fibres: locally nilpotent case) (2): at every prime
with nontrivial fiber, the corresponding localization of `S` is flat over `R`. -/

/- Lemma 10.128.10 (Critère de platitude par fibres: locally nilpotent case) (3): under the same
fiber condition, the localization is essentially finitely presented over `R`. -/

end
