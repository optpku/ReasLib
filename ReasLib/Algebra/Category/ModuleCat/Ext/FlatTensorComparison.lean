/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import ReasLib.Algebra.Category.ModuleCat.Ext.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat scalar extension for Hom and Ext

@stack 087R

This leaf owns the concrete scalar-extension comparison maps used by Lemma 15.66.4.
Each map first applies exact extension of scalars, then uses the extension-restriction
adjunction and the canonical tensor model of scalar extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

universe u

namespace CategoryTheory.ModuleCat.Ext.FlatTensorComparison

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

set_option maxHeartbeats 5000000

-- Proof strategy: use that extension of scalars is an additive functor and hence preserves the
-- zero morphism.

-- Proof strategy: apply additivity of `ModuleCat.extendScalars` to the pair `g`, `h`.

-- Proof strategy: evaluate both sides on a morphism and use the explicit tensor model for
-- extension of scalars to identify extension of `r • f` with `algebraMap R S r • map f`.

-- Proof strategy: specialize target naturality of `FlatBaseChange.map` to scalar multiplication
-- by `r` and rewrite extension of that scalar as multiplication by `algebraMap R S r`.

-- Proof strategy: factor `homComparison` through the 087Q tensor-Hom comparison with tensor
-- factor `S`, then use the extension-restriction adjunction and the canonical tensor model of
-- extension of scalars; every remaining factor is an isomorphism.

-- Proof strategy: factor the comparison as the 087Q Ext tensor comparison followed by the
-- canonical flat-base-change equivalence, and apply pseudo-coherence in degree `i < m`.

-- Proof strategy: over a Noetherian ring a finite module is `(-m)`-pseudo-coherent for every
-- natural cutoff `m`; apply `extComparison_isIso_of_isMPseudoCoherent` with `m = i + 1`.

end CategoryTheory.ModuleCat.Ext.FlatTensorComparison
