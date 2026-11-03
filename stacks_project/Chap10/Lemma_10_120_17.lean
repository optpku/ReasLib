/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DedekindDomain.IdealFactorization
import StacksCheckRecall

/-!
# Characterizations of Dedekind domains

@stack 034X
-/

@[expose] public section

universe u

variable (R : Type u) [CommRing R]

/- Lemma 10.120.17 (1): clauses (1) and (3) of Stacks `034X` identify unique prime-ideal
factorization with a Noetherian normal domain of Krull dimension at most one. -/

/- Lemma 10.120.17 (2): clauses (1) and (2) of Stacks `034X` say equivalently that the ring is a
Noetherian domain whose localization at every nonzero maximal ideal is a DVR. -/

