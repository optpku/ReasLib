/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Pushforward.Tensor
public import stacks_project.Chap36.Lemma_36_10_1_PseudoCoherent

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open CategoryTheory.DerivedCategory
open DerivedTensor.Right.Monoidal
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

/- Lemma 36.30.3 (1): if `f : X ⟶ S` is of finite presentation, `E` is pseudo-coherent,
and `G` is a bounded-above complex whose terms are finitely presented, flat over `S`, and
have proper support over `S`, then the derived pushforward of `E ⊗ᴸ Q(G)` is
pseudo-coherent. -/

/- Lemma 36.30.3 (2): under the same hypotheses, formation of the derived pushforward of
`E ⊗ᴸ Q(G)` commutes with every cartesian base change, meaning that the canonical
tensor-specific comparison to the pushforward formed using the ordinary termwise pullback of
`G` is an isomorphism. -/

