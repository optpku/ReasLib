/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-!
# Wedge multiplication on presheaves of relative differential forms

Objectwise wedge products on relative differential forms commute with restriction maps and
therefore assemble into morphisms of module presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace PresheafOfModules.DeRham

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

end PresheafOfModules.DeRham
