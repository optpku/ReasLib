/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Local
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cover-local cokernel properties of module sheaves

The root owner is an `ObjectProperty`, obtained by cover-localizing Mathlib's cokernel property.
The quasi-coherent form used in Chapter 17 is only one specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}

/-- Module sheaves which locally are cokernels of morphisms from `P`-objects to `Q`-objects. -/
def localCokernels
    (P Q : (U : C) → ObjectProperty (SheafOfModules.{w} (R.over U))) :
    ObjectProperty (SheafOfModules.{w} R) :=
  locally fun U ↦
    (MorphismProperty.ofObjectProperty (P U) (Q U)).cokernels

namespace localCokernels

variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Module sheaves which locally are cokernels of morphisms between quasi-coherent module
sheaves. -/
@[stacks 01C3 "local cokernel property"]
abbrev quasicoherent : ObjectProperty (SheafOfModules.{w} R) :=
  localCokernels
    (fun U ↦ SheafOfModules.isQuasicoherent (R.over U))
    (fun U ↦ SheafOfModules.isQuasicoherent (R.over U))

end localCokernels

end SheafOfModules.RingedSite
