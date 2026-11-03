/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.ArtinianQuotient
import StacksCheckRecall

/-!
# Permanence data for henselizations

Lemma 15.45.1 records faithful flatness, maximal-ideal compatibility, Artinian quotient
comparisons, and compatible quotient bases for henselizations and strict henselizations.

@stack 07QM
-/

@[expose] public section

@[stacks 07QM "Lemma 15.45.1 (3)"]
#check @IsHenselizationOf.map_maximalIdeal

@[stacks 07QM "Lemma 15.45.1 (5)"]
#check @IsStrictHenselizationOf.map_maximalIdeal

