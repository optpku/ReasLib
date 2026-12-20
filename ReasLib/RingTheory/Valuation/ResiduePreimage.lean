/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Residue preimages of valuation subrings

Let `A` be a local ring and `V` a valuation subring of its residue field.  The
preimage of `V` under the residue map is a canonical subring of `A`.  The
construction is independent of a chosen presentation of `V` as the image of
another valuation ring; this is the reusable interface needed by residue
field arguments.
-/

universe u

namespace ValuationSubring

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-! ### The construction and its map -/

/-- The subring of a local ring whose residue classes lie in `V`. -/
@[stacks 088Z "residue preimage of a valuation subring"]
noncomputable def residuePreimage (V : ValuationSubring (IsLocalRing.ResidueField A)) :
    Subring A :=
  V.toSubring.comap (IsLocalRing.residue A)

/-- Membership in a residue preimage is exactly the corresponding residue-field membership. -/
@[simp, stacks 088Z "residue-preimage membership"]
theorem mem_residuePreimage_iff
    (V : ValuationSubring (IsLocalRing.ResidueField A)) (x : A) :
    x ∈ residuePreimage V ↔ IsLocalRing.residue A x ∈ V :=
  Iff.rfl

/-- The residue map with codomain restricted to the chosen valuation subring. -/
@[stacks 088Z "restricted residue map"]
noncomputable def residueMap
    (V : ValuationSubring (IsLocalRing.ResidueField A)) :
    residuePreimage V →+* V :=
  ((IsLocalRing.residue A).comp (residuePreimage V).subtype).codRestrict V
    (fun x => x.2)

/-- Coercion of the restricted residue map agrees with the ordinary residue map. -/
@[simp, stacks 088Z "restricted residue map application"]
theorem residueMap_apply
    (V : ValuationSubring (IsLocalRing.ResidueField A))
    (x : residuePreimage V) :
    (residueMap V x : IsLocalRing.ResidueField A) = IsLocalRing.residue A x :=
  rfl

/-! ### Locality and maximal ideals -/

end Local

/-! ### Valuation-ring inheritance -/

section Valuation

variable {A : Type u} [CommRing A] [IsDomain A] [ValuationRing A]

end Valuation

end ValuationSubring
