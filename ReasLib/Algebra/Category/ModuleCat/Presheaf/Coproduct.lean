/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coproducts of module presheaves

Coproducts of dependent module presheaves are computed objectwise. This file packages the
evaluation isomorphism and the formulas needed to compare it with coproduct inclusions, maps,
and restriction morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe t u v w

namespace PresheafOfModules.Coproduct

variable {C : Type u} [Category.{v} C]
variable {R : Cᵒᵖ ⥤ RingCat.{w}}
variable {ι : Type t}
variable [Small.{w} ι]

/-- Evaluation of a coproduct of module presheaves is the coproduct of their evaluations. -/
@[stacks 01CF "objectwise coproduct of module presheaves"]
noncomputable def evaluationIso
    (F : ι → PresheafOfModules.{w} R) (U : Cᵒᵖ) :
    (∐ F).obj U ≅ ∐ fun i : ι ↦ (F i).obj U :=
  PreservesCoproduct.iso (PresheafOfModules.evaluation R U) F

end PresheafOfModules.Coproduct
