/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Profinite.Algebra
public import ReasLib.RingTheory.Algebraic.ResidueField
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits CommRingCat

universe u v

/- Lemma 61.5.6 (1): if primes of B lying over the same prime of A are
incomparable, then Spec(B) is profinite. -/

/- Lemma 61.5.6 (2): if A → B induces algebraic residue-field extensions, then
Spec(B) is profinite. -/

/- Lemma 61.5.6 (3): if A → B is a local isomorphism, then Spec(B) is
profinite. -/

/- Lemma 61.5.6 (4): if A → B identifies local rings, then Spec(B) is
profinite. -/

/- Lemma 61.5.6 (5): if A → B is weakly étale, then Spec(B) is profinite. -/

/- Lemma 61.5.6 (6): if A → B is quasi-finite, then Spec(B) is profinite. -/

/- Lemma 61.5.6 (7): if A → B is unramified, then Spec(B) is profinite. -/

/- Lemma 61.5.6 (8): if A → B is étale, then Spec(B) is profinite. -/

/- Lemma 61.5.6 (9): if B is a filtered colimit of A-algebras as in (1)–(8),
in the sense that each stage has profinite spectrum, then Spec(B) is
profinite. -/

