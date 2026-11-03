/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RelativeCech.BaseChange

/-!
# Base change of relative Čech complexes along 2-fibre products

A 2-fibre product square of categories fibred in groupoids over `(Sch/S)_fppf`
makes the Lemma 96.19.2 comparison `e⁻¹ K^•(f, F) ⟶ K^•(g, e⁻¹ F)` an
isomorphism of complexes of abelian presheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor FiberedCategoryOver.Groupoids Bicategory
open scoped Bicategory Simplicial

noncomputable section

universe u

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

/- Lemma 96.19.5: if
`V ⟶ U` by `h`, `V ⟶ Y` by `g`, `U ⟶ X` by `f`, and `Y ⟶ X` by `e`
is a 2-fibre product of categories fibred in groupoids over `(Sch/S)_fppf`
and `F` is an abelian presheaf on `X`, then the Lemma 96.19.2 comparison
`e⁻¹ K^•(f, F) ⟶ K^•(g, e⁻¹ F)` is an isomorphism of complexes of abelian
presheaves.

The 2-fibre-product hypothesis is `IsBilimit` of the packed cone
`⟨V, g, h, t.symm⟩` over the cospan `e, f`; equivalently `t.symm` is the
cone cell `g ≫ e ≅ h ≫ f`. -/

/- On the chosen 2-fibre product of `e` and `f` in `GroupoidsOver S`, the
canonical comparison is an isomorphism of complexes of abelian
presheaves. -/

end
