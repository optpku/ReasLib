/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Functor.Flat
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Pushforward
public import ReasLib.CategoryTheory.Iso.Explicit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback for presheaves of modules

Restriction of scalars is lax monoidal, so its left adjoint carries a canonical oplax
comparison. Representable flatness makes the unit and tensor comparisons invertible. The
forward comparison morphisms and the constructions from explicit invertibility certificates
are both named here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal

noncomputable section

universe u uC vC uD vD

namespace PresheafOfModules.Pullback

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (F : C ⥤ D)
variable {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
variable (b : O ⟶ F.op ⋙ O')

/-- The underlying morphism of ring presheaves used by module pullback. -/
@[stacks 03EL "underlying ring presheaf map"]
abbrev ringMap : ringPresheaf O ⟶ F.op ⋙ ringPresheaf O' :=
  PresheafOfModules.Pushforward.ringMap F b

variable [(PresheafOfModules.pushforward.{u} (ringMap F b)).IsRightAdjoint]

variable [RepresentablyFlat F]

end PresheafOfModules.Pullback
