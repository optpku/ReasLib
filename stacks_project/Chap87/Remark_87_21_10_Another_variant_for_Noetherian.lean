/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.NoetherianBaseChange
import StacksCheckRecall

/-!
# Relative base change for locally Noetherian formal algebraic spaces

The ring stability definition and the geometric transfer of its equivalent
local tests are recorded below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

#check (TopologicalRing.Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChangeBy :
  ∀ (P Q : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop), Prop)

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

/- Remark 87.21.10 (Another variant for Noetherian): If local properties P
and Q of morphisms of Noetherian adic rings satisfy stability of P under
completed base change by Q, the local tests for f : X ⟶ Y with P and
g : Z ⟶ Y with Q transfer to the second projection X ×_Y Z ⟶ Z with P. -/

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian
