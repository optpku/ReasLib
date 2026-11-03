/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products and pseudo-coherent derived tensor products

This leaf owns the product-preservation direction of the pseudo-coherence criterion.  Its
canonical comparison lives entirely in the derived category: the fixed-left view of the
two-variable derived tensor functor is applied to the degree-zero image of a family of modules.
This is the exact interface needed by homotopy-limit preservation.
@stack 0CYB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type u} [CommRing R]

end CategoryTheory.DerivedCategory.IsPseudoCoherent
