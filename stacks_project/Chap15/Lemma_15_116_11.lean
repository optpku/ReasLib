/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.ArtinSchreier
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.116.11

The Artin--Schreier generator and its ramification alternatives are owned by
`DVR.ArtinSchreier`.  This chapter entry is a traceable recall surface; downstream files can import
the ReasLib owner without importing Chapter 10 or the former proof-local normalization helpers.

@stack 09F0
-/

open DVR.ArtinSchreier

/- Lemma 15.116.11, Galois conclusion: the generated Artin--Schreier extension is Galois. -/

/- Lemma 15.116.11, cases (1)-(4): the extension lies in one of the four ramification
alternatives. -/

/- Lemma 15.116.11 (A): parameters in the base DVR force the trivial/unramified alternative. -/

/- Lemma 15.116.11 (B): a denominator prime to `p` forces total ramification. -/

/- In case (3), the totally ramified degree-`p` branch has ramification index exactly `p`. -/

/- Lemma 15.116.11 (C): a divisible denominator gives the purely inseparable residue
alternative. -/

#check @DVR.ArtinSchreier.Generator

end
