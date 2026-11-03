/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatTensorComparison
import StacksCheckRecall

/-!
# Flat base change for Hom and Ext

Lemma 15.66.4 identifies the canonical Hom and Ext comparison maps after a flat extension of
scalars.  ReasLib owns the explicit maps for an arbitrary ring homomorphism; this file records the
`algebraMap` specialization from the source.

@stack 087R
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.66.4 (1): for a flat map `R → R'` and a finitely presented `R`-module `M`,
the canonical map from `R' ⊗[R] Hom_R(M, N)` to the Hom group after scalar extension is an
isomorphism. -/
/- Lemma 15.66.4 (2): if `M` is `(-m)`-pseudo-coherent, the canonical Ext comparison is an
isomorphism in every degree `i < m`. -/
/- Lemma 15.66.4, final assertion: over a Noetherian ring, a finite source module satisfies the Ext
base-change comparison in every degree. -/
/- The two concrete base-change comparison morphisms are reusable setup data. -/
