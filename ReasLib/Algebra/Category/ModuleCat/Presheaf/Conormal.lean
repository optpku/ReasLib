/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel-cotangent module presheaves

A morphism of presheaves of commutative rings determines the presheaf whose value is the
cotangent module `ker(f) / ker(f) ^ 2`. This file owns that construction independently of any
topology, sheafification, or chosen presentation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe c v w

namespace PresheafOfModules.KernelCotangent

variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The objectwise kernel ideal of a morphism of commutative-ring presheaves. -/
abbrev ideal (f : R ⟶ S) (U : Cᵒᵖ) : Ideal (R.obj U) :=
  RingHom.ker ((f.app U).hom)

/-- The objectwise kernel-cotangent module `ker(f_U) / ker(f_U) ^ 2`. -/
abbrev obj (f : R ⟶ S) (U : Cᵒᵖ) : ModuleCat (R.obj U) :=
  ModuleCat.of (R.obj U) (ideal f U).Cotangent

end PresheafOfModules.KernelCotangent
