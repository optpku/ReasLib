/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.CategoryTheory.Limits.Types.Images

/-!
# The walking idempotent

The one-object category of the multiplicative monoid `Bool` is the walking idempotent: `true` is
the identity and `false` is a freely distinguished idempotent.  Colimits of this shape detect
idempotent completeness.

For `Type`, this file gives an explicit colimit cocone whose vertex is the image of the
distinguished endomorphism.  Its carrier and structural maps are concrete; only functorial and
universal-property laws are deferred.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Limits

/-- The walking-idempotent category, implemented as the one-object category of the two-element
idempotent monoid `Bool`. -/
@[stacks 09P8 "walking-idempotent category"]
abbrev WalkingIdempotent := SingleObj Bool

namespace WalkingIdempotent

/-- The unique object of `WalkingIdempotent`. -/
abbrev star : WalkingIdempotent := SingleObj.star Bool

/-- The distinguished nonidentity idempotent endomorphism of `WalkingIdempotent`. -/
abbrev idem : End star := SingleObj.toEnd Bool false

/- Proof strategy: define `IsFiltered.cocone_objs` using `star` and identity maps, and define
`IsFiltered.cocone_maps` using `idem`; after `SingleObj.comp_as_mul`, the four Boolean cases are
equal because `false` is absorbing. The object `star` supplies nonemptiness. -/

/- Proof strategy: forward, split `M.map idem`; the retraction from `M.obj star` is the cocone leg,
and the section followed by an arbitrary cocone leg is its universal descent. Conversely, encode
an arbitrary idempotent `p : End X` as a walking-idempotent diagram. Its colimit leg `q : X ⟶ L`
and the descent `d : L ⟶ X` induced by the cocone with leg `p` satisfy `q ≫ d = p`; colimit
uniqueness and `p ≫ q = q` give `d ≫ q = 𝟙 L`. -/

variable (M : WalkingIdempotent ⥤ Type u)

/- Proof strategy: rewrite the left side with `Functor.map_comp`, then use
`SingleObj.comp_as_mul` and `BooleanRing.mul_self false` to identify `idem ≫ idem` with `idem`. -/

/- Proof strategy: split `a : Bool`; for `true`, use `M.map_id`, and for `false`, use
`map_idem M`. In both cases reduce the range-factorization map and the constant functor map. -/

/- Proof strategy: unfold `imageCocone`. -/

/- Proof strategy: unfold `imageCocone` and use the component formula for
`SingleObj.natTrans`. -/

/-- The explicit descent map from the image cocone to any other cocone. -/
def imageDesc (s : Cocone M) : Types.Image (M.map (X := star) (Y := star) idem.asHom) ⟶ s.pt :=
  ↾fun x ↦ s.ι.app star x.1

/- Proof strategy: unfold `imageDesc`. -/

/- Proof strategy: eliminate the unique object `j`, use the cocone relation `s.w idem`, and
evaluate the range-factorization map. The remaining pointwise equality says that a cocone leg is
constant along `M.map idem`. -/

/- Proof strategy: use extensionality on the image subtype. Represent each image element as
`M.map idem x`, apply `hm` at `star`, and use `map_idem M`. -/

/- Proof strategy: apply `colimit.isoColimitCocone_ι_hom` and unfold `imageColimitCocone`. -/

/-- The regular Bool action, whose distinguished endomorphism is the constant-false map. -/
def regularDiagram : WalkingIdempotent ⥤ Type :=
  SingleObj.functor
    ((TypeCat.endEquiv Bool).toMonoidHom.comp
      (MulAction.toEndHom : Bool →* Function.End Bool))

/- Proof strategy: compose the colimit injection with `colimitIsoImage` and use
`colimit_ι_comp_colimitIsoImage_hom` to identify it with the range factorization of left
multiplication by `false`. That function sends both Boolean values to `false`, contradicting
bijectivity. -/

end WalkingIdempotent

end CategoryTheory.Limits
