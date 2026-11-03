/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.LocalMap.Unramified
public import ReasLib.RingTheory.Unramified.DiscreteValuationRing
import StacksCheckRecall

@[expose] public section

open Ideal IsLocalRing

universe u v

/- Lemma 41.3.3 (1): an unramified local homomorphism of Noetherian local rings induces a
finite module on their maximal-ideal completions. -/

/- Lemma 41.3.3 (2): if the residue-field map of an unramified local homomorphism of
Noetherian local rings is bijective, then the induced map on maximal-ideal completions is
surjective. -/

/- Lemma 41.3.3 (3): if the source residue field is separably closed, then an unramified local
homomorphism of Noetherian local rings induces a surjection on maximal-ideal completions. -/

/- Lemma 41.3.3 (4): for complete discrete valuation rings, being formally unramified and
essentially of finite type is equivalent to a chosen source uniformizer mapping to a target
uniformizer together with a finite separable residue-field extension and essential finite type. -/

end
