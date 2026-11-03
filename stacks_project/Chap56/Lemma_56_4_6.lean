/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FilteredColimitExtension.Noetherian
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

namespace ModuleCat

/- Lemma 56.4.6 (1): a functor between finitely generated modules over Noetherian
rings extends uniquely, compatibly up to natural isomorphism, preserving filtered colimits. -/

/- Lemma 56.4.6 (2): if `F` is additive, then the filtered-colimit-preserving
extension `F'` is additive. -/

/- Lemma 56.4.6 (3): if `F` is additive, then `F'` commutes with arbitrary
direct sums. -/

/- Lemma 56.4.6 (4): if `F` is right exact, then so is `F'`. In particular, if `F`
is exact then `F'` is right exact. -/

/- Lemma 56.4.6 (5): if `F` is left exact, then so
is `F'`. In particular, if `F` is exact then `F'` is left exact. -/

end ModuleCat
