/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally finite-free retracts

This file owns the local retract property for a sheaf of modules over an arbitrary sheaf of
rings.  Commutativity and monoidal structure belong to the duality applications, not to the
property itself.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace FiniteFreeRetract

/-- The object property of module sheaves which locally, after every base restriction, belong to
the retract closure of finite free module sheaves. -/
def localProperty (R : Sheaf J RingCat.{w}) :
    ObjectProperty (SheafOfModules.{w} R) :=
  fun M ↦ ∀ U : C,
    ∃ (I : Type (max u v)) (Ui : I → Over U), (J.over U).CoversTop Ui ∧
      ∀ i : I,
        finiteFreeRetractModuleProperty ((R.over U).over (Ui i))
          ((M.over U).over (Ui i))

/-- A module sheaf is locally a retract of a finite free module if its restrictions belong to
`localProperty R`. -/
@[stacks 0FNY "local finite-free retract hypothesis"]
class IsLocal (M : SheafOfModules.{w} R) : Prop where
  /-- Membership in the canonical local finite-free-retract object property. -/
  property : localProperty R M

section FiniteLocallyFree

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end FiniteLocallyFree

end FiniteFreeRetract

end SheafOfModules.RingedSite
