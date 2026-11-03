/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Coherence.Target

/-!
# Self-fibre-product comparisons under base change

The identity `τ ★ id_pr_R = id_g ★ τ'` for the self 2-fibre products of a morphism
`f : U ⟶ X` and of its base change along `g : X' ⟶ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open scoped Bicategory CategoryTheory.TwoFibreProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids

variable {S : Scheme.{u}} {U X X' : GroupoidsOver S}

end AlgebraicGeometry.Groupoids

