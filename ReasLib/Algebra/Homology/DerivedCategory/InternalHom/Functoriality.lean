/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of derived internal Hom

@stack 0BYN
@stack 0A65
@stack 0A67
@stack 0A8J
@stack 0A6B
@stack 0A8W

The generic closed-monoidal leaves own two-variable internal-Hom maps, parametrized adjunctions,
and composition.  This file gives their short module-derived-category spellings.  An explicit
fixed-right tensor model transports canonical derived tensoring to the ambient tensor; it stays
visible because a closed structure alone does not determine that comparison.

The module facade follows Mathlib's same-universe `ModuleCat` monoidal instance.  The generic
closed and derived-tensor owners imported below remain category- and universe-polymorphic.
-/

@[expose] public section

noncomputable section

universe w u

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped _root_.DerivedInternalHom CategoryTheory.DerivedCategory.DerivedTensor

namespace CategoryTheory.DerivedCategory.InternalHom

variable {A : Type u} [CommRing A]
variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

/-- The map of selected derived internal-Hom objects, contravariant in the source and covariant
in the target, with the closed owner supplied explicitly. -/
@[stacks 0E1U "derived internal-Hom map from an explicit owner"]
noncomputable abbrev mapOf
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    {K₁ K₂ L₁ L₂ : DerivedCategory (ModuleCat.{u} A)}
    (fK : K₂ ⟶ K₁) (fL : L₁ ⟶ L₂) :
    RHom[H](K₁, L₁) ⟶ RHom[H](K₂, L₂) :=
  MonoidalClosed.internalHomMapOf H fK fL

namespace TensorLeft

end TensorLeft

namespace TensorSource

end TensorSource

namespace TensorRight

end TensorRight

end CategoryTheory.DerivedCategory.InternalHom
