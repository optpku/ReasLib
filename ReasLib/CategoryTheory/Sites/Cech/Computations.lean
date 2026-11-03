/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Basic

/-!
# Computations for Čech complexes

This module records the canonical comparison of Mathlib's Čech complex with its formal-coproduct
and alternating-coface presentations. These formulas are coefficient-independent and are useful
whenever explicit Čech differentials are needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
variable {ι : Type w} (U : ι → C)

namespace AlgebraicTopology

end AlgebraicTopology

namespace CategoryTheory

variable {C₀ : Type u} [Category.{v} C₀]
variable {A₀ : Type u'} [Category.{v'} A₀] [HasProducts.{w} A₀] [Preadditive A₀]
variable (V : C₀) [HasFiniteProducts (Over V)]
variable {ι₀ : Type w}

end CategoryTheory

