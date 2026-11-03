/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/- 59.56.0.1 -/
@[stacks 04JK]
 #check (AlgebraicGeometry.Scheme.Etale.stalkGaloisAction :
    ∀ {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω],
      (s : Spec (.of Ω) ⟶ S) → (σ : Over.mk s ≅ Over.mk s) →
      (F : S.Etaleᵒᵖ ⥤ Type u) →
      (Scheme.pointSmallEtale s).presheafFiber.obj F →
        (Scheme.pointSmallEtale s).presheafFiber.obj F)

/- The action on a canonical stalk generator. -/

/- The underlying scheme map of a transformed pointed lift. -/

end AlgebraicGeometry.Scheme.Etale
