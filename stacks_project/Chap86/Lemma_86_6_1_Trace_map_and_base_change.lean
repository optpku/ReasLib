/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.BaseChange.Trace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

universe u

/- Lemma 86.6.1 (Trace map and base change): in cartesian diagram 86.4.0.1 of
algebraic spaces over a scheme S, the whiskered counits 1 ⋆ Tr_f and Tr_{f'} ⋆ 1
agree after the canonical base-change maps β = map and
α = DerivedBaseChange.map fAdj f'Adj baseChangeIso.symm. Equivalently, for every
K the composite β at a(K), then Rf'_*(α_K), then Tr_{f'} at Lg^* K, equals
Lg^*(Tr_{f,K}). -/

