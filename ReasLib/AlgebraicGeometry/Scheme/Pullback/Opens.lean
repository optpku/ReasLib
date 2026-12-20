/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Open restrictions of scheme pullbacks
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Pullback

variable {S X Y : Scheme.{u}}

/-- The morphism from a pullback of compatible open restrictions to the original
pullback. -/
@[stacks 01JR]
noncomputable def mapResLE
    (f : X ⟶ S) (g : Y ⟶ S)
    (U : S.Opens) (V : X.Opens) (W : Y.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ g ⁻¹ᵁ U) :
    pullback (f.resLE U V hV) (g.resLE U W hW) ⟶ pullback f g :=
  pullback.map (f.resLE U V hV) (g.resLE U W hW) f g V.ι W.ι U.ι
    (Scheme.Hom.resLE_comp_ι f hV) (Scheme.Hom.resLE_comp_ι g hW)

end AlgebraicGeometry.Scheme.Pullback
