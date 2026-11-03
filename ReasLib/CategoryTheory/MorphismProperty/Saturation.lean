/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.Order.Closure
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.SaturationAxiom

/-!
# Saturation of a morphism property

The saturation of `S : MorphismProperty C` consists of the morphisms sent to isomorphisms by the
canonical localization functor `S.Q`.  This operation is packaged as a `ClosureOperator`; its
fixed points are the saturated morphism properties.

The construction is meaningful without a calculus of fractions.  The two-sided description and
the inheritance of fraction calculi are exposed separately under their precise additional
hypotheses.
-/

@[expose] public section

universe v v₂ u w

namespace CategoryTheory
namespace MorphismProperty

variable {C : Type u} [Category.{v} C]

/- `saturation` below owns its computational map directly. Its three construction laws are
implementation details; downstream mathematics should use the generic `ClosureOperator`
API. -/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: for `S ≤ T`, factor `T.Q` through the localization at `S`. The comparison
functor carries every morphism inverted by `S.Q` to an isomorphism, and the canonical comparison
with `T.Q` reflects membership in the localization-inversion operation for `T`. -/

/- Proof strategy: this is exactly `S.Q_inverts`, viewed as the inclusion of `S` in the inverse
image of the isomorphism property along `S.Q`. -/

/- Proof strategy: localizing at the morphisms already inverted by `S.Q` has the same universal
property as localizing at `S`. Compare both canonical localization models, use preservation and
reflection of isomorphisms by the comparison equivalence for one inclusion, and use
`leSaturation` for the other. -/

end Implementation

/- Proof strategy: unfold the explicit computational field of `saturation`. -/

/- Proof strategy: rewrite with `saturation.apply` and unfold membership in `inverseImage` and
`isomorphisms`. -/

/- Proof strategy: compare `L` with `S.Q` using
`Localization.equivalenceFromModel L S` and
`Localization.qCompEquivalenceFromModelFunctorIso L S`; equivalences and naturally isomorphic
functors preserve and reflect isomorphisms. -/

variable (S : MorphismProperty C)

/- Proof strategy: represent the inverse of `S.Q.map f` once by a left fraction and once by a
right fraction, then clear denominators with `map_eq_iff_postcomp` and
`map_eq_iff_precomp`. Conversely, the two composite witnesses supply a right inverse and a left
inverse for `S.Q.map f`, hence an `IsIso` instance. -/

/- Proof strategy: represent the required localized arrows by left fractions over `S`. For Ore
squares and cancellation, clear the remaining equality with `map_eq_iff_postcomp`; each resulting
denominator belongs to `S`, hence to `saturation S` by extensivity. -/

/- Proof strategy: dualize `saturation.left.hasCalculusOfFractions`, using right-fraction
representatives and `map_eq_iff_precomp`; extensivity again puts every old denominator in
`saturation S`. -/

/- Proof strategy: rewrite `saturation.apply`; the result is the canonical
`HasSaturationAxiom.inverseImage` instance applied to the isomorphism property and `S.Q`. -/

/- Proof strategy: if `S` is fixed, transport `saturation.hasSaturationAxiom S` across
`ClosureOperator.IsClosed.closure_eq`. Conversely, use
`saturation.mem_iff_two_sided`: the saturation axiom applied to `h`, `f`, and `g` proves
`saturation S ≤ S`, while `saturation.le_closure S` supplies the reverse inclusion. -/

/- Proof strategy: the forward implication composes the assumed inclusion with
`saturation.le_closure S`. For the reverse implication, turn the three instances on `T` into
the fixed-point fact given by `saturation.isClosed_iff`, then apply
`saturation.closure_min`. -/

end MorphismProperty
end CategoryTheory
