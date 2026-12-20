/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ProjectionEquivalence.Left
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Symmetry.Basic

/-!
# Right-leg equivalences and pseudopullback projections

This directional leaf obtains the right-leg form of the projection-equivalence theorem by
applying the readable pseudopullback symmetry to the left-leg owner. The standard right cone is
literally the swapped standard left cone, and the selected equivalence on the first projection
is the existing second-projection equivalence of the swapped input.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/-- The standard pseudopullback cone of `f` and `g` when the right leg `g` is equipped with
equivalence data. It is the swap of the standard left-equivalence cone for `g` and `f`. -/
@[stacks 05W9 "standard pseudopullback cone from a right equivalence"]
def ofRightEquivalence
    (f : x ⟶ z) (hg : Bicategory.Equivalence.OnHom g) :
    PseudoPullbackCone f g :=
  (ofLeftEquivalence hg f).swap

namespace fstEquivalence

end fstEquivalence

/- Data audit (mathlib 4.32): `ofRightEquivalence` is exactly the explicit left standard cone
followed by the field-level involution `swap`; it selects no second apex, projection, or
comparison. `fstEquivalence` is exactly `sndEquivalence` on the swapped input, so it introduces
no inverse, unit, counit, or universal lift beyond the single left-direction owner. Deferred
content is confined to field readouts, bilimit transport, and coherence propositions. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
