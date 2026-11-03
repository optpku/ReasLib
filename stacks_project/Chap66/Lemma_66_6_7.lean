/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPair.FiniteFibers
import StacksCheckRecall

/-!
# Finite fibres of étale morphisms with quasi-compact kernel-pair projections

An étale morphism from a scheme to an algebraic space, whose represented kernel-pair
projections are quasi-compact, has finite fibres on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}

/- Lemma 66.6.7 (1): an étale morphism from a scheme to an algebraic space has finite
fibres on points when both represented kernel-pair projections are quasi-compact. -/

/- Lemma 66.6.7 (2): the canonical morphism from the represented kernel pair to the
algebraic space also has finite fibres on points under the same hypotheses. -/

/- Quasi-compactness of the étale morphism implies finiteness of its fibres on points. -/

/- Quasi-compactness of the étale morphism also gives finite fibres for the kernel pair. -/

