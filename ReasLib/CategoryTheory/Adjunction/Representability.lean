/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-!
# Representability criteria for adjoints

Pointwise representability of the appropriate Hom-presheaves gives a left adjoint through
mathlib's canonical partial-adjoint owner.
-/

@[expose] public section

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace partialRightAdjoint

/-- A chosen representation of `F.op ⋙ yoneda.obj Y.obj` is canonically isomorphic to the
representing object selected by the partial right adjoint of `F`. -/
noncomputable def iso {F : C ⥤ D} (Y : F.PartialRightAdjointSource) {X : C}
    (Q : (F.op ⋙ yoneda.obj Y.obj).RepresentableBy X) :
    X ≅ F.partialRightAdjointObj Y :=
  Q.uniqueUpToIso (F.op ⋙ yoneda.obj Y.obj).representableBy

end partialRightAdjoint

end CategoryTheory.Functor
