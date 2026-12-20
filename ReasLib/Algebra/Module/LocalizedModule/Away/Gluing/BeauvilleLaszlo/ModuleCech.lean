/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo

import Mathlib.Tactic.CrossRefAttribute

/-!
# The module Beauville-Laszlo Cech sequence

Tensoring the ring-level Beauville-Laszlo Cech sequence with a module and transporting along the
tensor unit and product-distribution isomorphisms gives the displayed module Cech sequence.

@stack 0F1R
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory ModuleCat MonoidalCategory
open scoped TensorProduct

section

variable {R : Type u} [CommRing R]
variable (R' : Type u) [CommRing R'] [Algebra R R']
variable (M : Type u) [AddCommGroup M] [Module R M]

/-- Tensoring a module object on the left realizes the ordinary tensor-product module. -/
@[stacks 0F1R "tensor-left object as an ordinary tensor-product module"]
noncomputable def tensorLeft_obj_tensorProductIso
    (N : Type u) [AddCommGroup N] [Module R N] :
    (tensorLeft (of R M)).obj (of R N) ≅ of R (M ⊗[R] N) :=
  Iso.refl _

/-- The displayed middle module in the module Beauville-Laszlo Cech sequence. -/
@[stacks 0F1R "middle module in the Beauville-Laszlo Cech sequence"]
abbrev beauvilleLaszloModuleCechMiddleModule (f : R) : Type u :=
  let _ : Algebra R R' := (algebraMap R R').toAlgebra
  (M ⊗[R] R') × (M ⊗[R] Localization.Away f)

end
