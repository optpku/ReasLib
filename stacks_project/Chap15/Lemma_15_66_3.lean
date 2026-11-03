/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Ext.TensorComparison
import StacksCheckRecall

/-!
@stack 087Q

Lemma 15.66.3 is recalled from the canonical Hom and Ext tensor-comparison maps and their
invertibility criteria.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.66.3 (1) (087Q): the Hom tensor comparison is an isomorphism for a finitely presented
source and a flat tensor factor. -/
/- Lemma 15.66.3 (2) (087Q): the degree-`i` Ext tensor comparison is an isomorphism for
`i < m` when the source is `(-m)`-pseudo-coherent and the tensor factor is flat. -/
/- The two concrete comparison morphisms are reusable data owners. -/
#check @CategoryTheory.ModuleCat.Ext.TensorComparison.homComparison
#check @CategoryTheory.ModuleCat.Ext.TensorComparison.extComparison

/- The linear-map form underlying clause (1). -/
