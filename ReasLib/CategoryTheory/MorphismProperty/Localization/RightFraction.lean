/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Right fractions in the canonical localization

This leaf gives the short canonical-localization specialization of mathlib's
general `RightFraction.map` API.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty

open Localization

variable {C : Type u} [Category.{v} C]

namespace RightFraction

variable {W : MorphismProperty C}
variable {X Y : C}

/-- The morphism in the canonical localization represented by a right fraction.

For an arbitrary functor inverting `W`, use the more general `RightFraction.map`; this
specialization fixes the canonical localization functor `W.Q`. -/
noncomputable def mapQ (φ : W.RightFraction X Y) :
    W.Q.obj X ⟶ W.Q.obj Y :=
  φ.map W.Q W.Q_inverts
/- Axiom audit: the source, target, denominator, numerator, and map are all inherited explicit
data from `φ` and `W.Q`. `mapQ` introduces no choice beyond the canonical localization owner. -/

/- Proof strategy: specialize `RightFraction.map_s_comp_map` to `W.Q` and `W.Q_inverts`. -/

/- Proof strategy: specialize `RightFraction.map_ofHom` to `W.Q` and `W.Q_inverts`. -/

/- Proof strategy: specialize `RightFraction.map_eq_iff` to the canonical localization `W.Q`. -/

end RightFraction

end CategoryTheory.MorphismProperty
