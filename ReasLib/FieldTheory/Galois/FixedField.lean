/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Inclusions between fixed fields

This leaf packages the contravariant algebra map on fixed fields induced by an inclusion of
subgroups.  Naming the construction avoids repeatedly unfolding `IntermediateField.inclusion`
when a tower of fixed fields is used downstream.
@stack 0BU6
-/

universe u v

namespace IntermediateField

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- A subgroup inclusion `H ≤ H'` induces the canonical algebra structure of `E^H` over
`E^H'`. -/
@[reducible, stacks 0BU6 "fixed-field algebra map along subgroup inclusion"]
def fixedFieldAlgebraOfLe {H H' : Subgroup Gal(E / F)} (h : H ≤ H') :
    Algebra (fixedField H') (fixedField H) :=
  ((inclusion (fixedField_le h)).toRingHom).toAlgebra

-- Proof strategy: unfold `fixedFieldAlgebraOfLe`; the algebra map of
-- `RingHom.toAlgebra` is definitionally the ring homomorphism induced by the intermediate-field
-- inclusion.

section FiniteGalois

variable [FiniteDimensional F E] [IsGalois F E]

-- Proof strategy: install `fixedFieldAlgebraOfLe h`, rewrite its algebra map with
-- `algebraMap_fixedFieldAlgebraOfLe`, and prove the scalar-tower algebra-map identity by
-- extensionality in the ambient field `E`.

-- Proof strategy: use the finite Galois correspondence: normality of `H` inside `H'` makes the
-- fixed field of `H` normal over the fixed field of `H'`.  Pin the named inclusion and scalar
-- tower, then specialize Mathlib's normal-fixed-field theorem to the subgroup `H.subgroupOf H'`.

-- Proof strategy: install `fixedField_isScalarTower_of_le` and
-- `fixedField_normal_of_normal`; finite-dimensionality and separability descend to intermediate
-- fields, so the standard `IsGalois` constructor gives the relative fixed-field extension.

-- Proof strategy: unfold membership in `H.subgroupOf H'` and the kernel.  Elements of `H` fix
-- every element of `fixedField H`; evaluate `AlgEquiv.restrictNormalHom` on an arbitrary fixed
-- element and use `IntermediateField.mem_fixedField_iff`.

-- Proof strategy: rewrite the kernel of `AlgEquiv.restrictNormalHom` with
-- `IntermediateField.restrictNormalHom_ker`, then identify the fixing subgroup of
-- `fixedField H` with `H` using `IntermediateField.fixingSubgroup_fixedField`; transport the
-- result through `subgroupEquivAlgEquiv H'`.

-- Proof strategy: apply `AlgEquiv.restrictNormalHom_surjective` to the normal relative extension
-- `fixedField H / fixedField H'`; use the Galois correspondence to lift the resulting ambient
-- automorphism to an element of `H'` and simplify the defining composite.

-- Proof strategy: use `QuotientGroup.injective_lift_iff` with
-- `fixedFieldRestrictHom_ker` for injectivity and
-- `QuotientGroup.lift_surjective_of_surjective` with
-- `fixedFieldRestrictHom_surjective` for surjectivity.

-- Proof strategy: apply `Nat.card_congr` to the equivalence obtained from
-- `Equiv.ofBijective (fixedFieldQuotientHom h) (fixedFieldQuotientHom_bijective h)` and orient
-- the resulting equality as displayed.

-- Proof strategy: unfold `fixedFieldQuotientHom` and apply `QuotientGroup.lift_mk`; no choice of
-- quotient representative is involved.

end FiniteGalois

end IntermediateField
