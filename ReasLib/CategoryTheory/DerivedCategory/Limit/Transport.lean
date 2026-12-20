/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Transport
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Transport of Sequential Derived Limits

An isomorphism of sequential inverse systems transports Milnor triangles,
derived-limit presentations, and compatible comparison data. The product of
the target tower is obtained canonically from the product stored by the source
presentation; no ambient countable-product assumption is required.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe v u

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

namespace HasMilnorTriangle

namespace TowerIso

/-- The first map of a Milnor triangle after transporting its tower along an
isomorphism of sequential inverse systems. -/
noncomputable def inclusion {Ksys Lsys : SequentialInverseSystem D}
    [HasProduct Ksys.family] [HasProduct Lsys.family] {K : D}
    (h : HasMilnorTriangle Ksys K) (e : Ksys ≅ Lsys) :
    K ⟶ ∏ᶜ Lsys.family :=
  h.ι ≫ (SequentialInverseSystem.productIso e).hom

/-- The connecting map of a Milnor triangle after transporting its tower along
an isomorphism of sequential inverse systems. -/
noncomputable def connecting {Ksys Lsys : SequentialInverseSystem D}
    [HasProduct Ksys.family] [HasProduct Lsys.family] {K : D}
    (h : HasMilnorTriangle Ksys K) (e : Ksys ≅ Lsys) :
    ∏ᶜ Lsys.family ⟶ K⟦(1 : ℤ)⟧ :=
  (SequentialInverseSystem.productIso e).inv ≫ h.δ

end TowerIso

namespace WithMap

end WithMap

end HasMilnorTriangle

namespace IsDerivedLimit

namespace TowerIso

end TowerIso

namespace Comparison

end Comparison

end IsDerivedLimit

end

end CategoryTheory
