/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.PolynomialModuleLift
import StacksCheckRecall

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v w

/- Lemma 52.4.3 (1): after increasing the exponent and restricting the coefficient maps, every
finite module over a Noetherian algebra has a unique compatible graded polynomial-module lift. -/

/- Lemma 52.4.3 (2): evaluation of any compatible graded polynomial-module lift is the canonical
inclusion from the powered Rees module into the Rees module of the original ideal. -/

