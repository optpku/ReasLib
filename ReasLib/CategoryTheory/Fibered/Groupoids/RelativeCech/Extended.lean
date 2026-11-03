/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Homotopy.Contractible
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.RelativeCech.Complex

/-!
# The extended relative Čech complex of a 1-morphism of categories fibred in groupoids

The coaugmentation `F ⟶ f_{0,*} f_0⁻¹ F`, the ℕ-indexed extended complex
obtained by placing that term in degree 0, and contractibility when the
1-morphism admits a section up to 2-isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Functor
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS wA

namespace CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech

open Cech

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

end CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech
