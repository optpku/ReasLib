/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.FunctorialInjectives
public import ReasLib.CategoryTheory.SmallObject.BoundedIteration

/-!
# Ordinal indices for transfinite injective towers of abelian sheaves

The index category of a tower ending at an ordinal `β` is the closed interval of ordinals up to
`β`. For a stage `α < β`, `nextIndex` takes its successor in that same interval. The file also
checks the existence of colimits in abelian sheaves of the size needed for these diagrams under
the weak sheafification and universe assumptions.
-/

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.SmallObject

universe wI w v u

namespace CategoryTheory.AbelianSheaf.InjectiveTower

noncomputable section

variable {C : Type u} [Category.{v} C] (K : GrothendieckTopology C)
variable [HasWeakSheafify K AddCommGrpCat.{max u v}]
variable [HasFunctorialInjectives AddCommGrpCat.{max u v}]
variable [UnivLE.{w, max u v}]

/-- The closed ordinal interval indexing the tower with top `β`. -/
abbrev Shape (β : Ordinal.{w}) := SmallObject.SuccStruct.OrdinalBounded.Shape β

/-- The type of ordinal stages strictly below `β`. -/
abbrev Below (β : Ordinal.{w}) := Set.Iio β

/-- The index immediately after `α < β` in the single bounded diagram ending at `β`. -/
noncomputable abbrev nextIndex {β : Ordinal.{w}} (α : Below β) : Shape β :=
  Order.succ (SmallObject.SuccStruct.OrdinalBounded.index α.property.le)

#guard_msgs(drop info) in
#synth HasColimitsOfSize.{w, w} (Sheaf K AddCommGrpCat.{max u v})

end

end CategoryTheory.AbelianSheaf.InjectiveTower
