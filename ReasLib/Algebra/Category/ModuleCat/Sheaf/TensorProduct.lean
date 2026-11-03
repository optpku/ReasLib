/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

/-! # Sheafified tensor products of module sheaves -/

@[expose] public section

open CategoryTheory

noncomputable section

universe uR v uC vC

namespace ModuleCat.TensorProduct.Sheaf

variable {C : Type uC} [Category.{vC} C]
variable (J : GrothendieckTopology C) (R : Type uR) [CommRing R]
variable [HasSheafify J (ModuleCat.{v} R)]

end ModuleCat.TensorProduct.Sheaf

end
