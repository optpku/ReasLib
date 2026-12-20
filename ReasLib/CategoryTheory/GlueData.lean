/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.GlueData
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal properties of categorical gluing data

This file exposes the outgoing mapping property of a glued object as a canonical equivalence.
It is usable in any category admitting the multicoequalizer associated to the gluing diagram.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.GlueData

variable {C : Type u} [Category.{v} C]
variable (D : GlueData C) [HasMulticoequalizer D.diagram]

/-- A family of maps from the charts of `D` to `Y` which agrees across every overlap. -/
@[stacks 01JB "compatible gluing family"]
def CompatibleFamily (Y : C) :=
  { φ : ∀ i, D.U i ⟶ Y //
    ∀ i j, D.f i j ≫ φ i = (D.t i j ≫ D.f j i) ≫ φ j }

/-- Descend a compatible family of maps from the charts to the glued object. -/
@[stacks 01JB "categorical gluing descent"]
noncomputable def desc (Y : C) (φ : ∀ i, D.U i ⟶ Y)
    (hφ : ∀ i j, D.f i j ≫ φ i = (D.t i j ≫ D.f j i) ≫ φ j) :
    D.glued ⟶ Y :=
  Multicoequalizer.desc D.diagram Y φ (fun ⟨i, j⟩ ↦ hφ i j)

/-- Descend a bundled compatible family, avoiding repeated projection of its compatibility proof. -/
@[stacks 01JB "bundled gluing descent"]
noncomputable def descFamily (Y : C) (φ : D.CompatibleFamily Y) : D.glued ⟶ Y :=
  D.desc Y φ.1 φ.2

end CategoryTheory.GlueData
