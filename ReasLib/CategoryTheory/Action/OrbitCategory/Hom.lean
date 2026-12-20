/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.Action.QuotientHom
public import ReasLib.CategoryTheory.Action.OrbitCategory

/-!
# Morphisms in the orbit category

Evaluation at the identity coset identifies the equivariant maps
`G ⧸ H → G ⧸ K` with the `H`-fixed cosets of `G ⧸ K`. A coset `γK`
is fixed by `H` precisely when `γ⁻¹ H γ ≤ K`. For a fixed coset `x`,
the inverse sends `x` to the map `gH ↦ g • x`.

`Subgroup.orbitCategoryHomEquivFixedPoints` packages the two constructions
as an equivalence.
-/

@[expose] public section

universe u

open CategoryTheory
open QuotientGroup

namespace Subgroup

variable {G : Type u} [Group G]

/-- Evaluation at the identity coset sends a morphism in the orbit category to its corresponding
`H`-fixed coset in `G ⧸ K`. -/
def orbitCategoryHomEvalOne (H K : O(G)) :
    (H ⟶ K) → MulAction.fixedPoints (H : Subgroup G) (G ⧸ K) :=
  fun α ↦ ⟨α.toFun ((1 : G) : G ⧸ H), quotient_mulActionHom_apply_one_mem_fixedPoints α⟩

/-- An `H`-fixed coset has stabilizer containing `H`. -/
private theorem fixed_points_le_stabilizer_quotient (H K : O(G))
    (x : MulAction.fixedPoints (H : Subgroup G) (G ⧸ K)) :
    (H : Subgroup G) ≤ MulAction.stabilizer G (x : G ⧸ K) := by
  -- Rewrite fixedness as a stabilizer condition for each element of `H`.
  intro h hh
  rw [MulAction.mem_stabilizer_iff]
  exact (MulAction.mem_fixedPoints.mp x.2) ⟨h, hh⟩

/-- The orbit map attached to an `H`-fixed coset is `G`-equivariant. -/
private theorem orbitCategoryHomOfFixedPoint_map_smul (H K : O(G))
    (x : MulAction.fixedPoints (H : Subgroup G) (G ⧸ K))
    (g : G) (q : G ⧸ H) :
    MulAction.ofQuotientStabilizer G (x : G ⧸ K)
      (Subgroup.quotientMapOfLE (fixed_points_le_stabilizer_quotient H K x) (g • q)) =
      g • MulAction.ofQuotientStabilizer G (x : G ⧸ K)
        (Subgroup.quotientMapOfLE (fixed_points_le_stabilizer_quotient H K x) q) := by
  -- Pass the action through the quotient map, then through the quotient-stabilizer map.
  rw [quotientMapOfLE_smul]
  simpa using
    (MulAction.ofQuotientStabilizer_smul G (x : G ⧸ K) g
      (Subgroup.quotientMapOfLE (fixed_points_le_stabilizer_quotient H K x) q))

/-- An `H`-fixed coset determines the equivariant map `gH ↦ g • x`. -/
def orbitCategoryHomOfFixedPoint (H K : O(G)) :
    MulAction.fixedPoints (H : Subgroup G) (G ⧸ K) → (H ⟶ K) :=
  fun x ↦
    { toFun := fun q ↦
        MulAction.ofQuotientStabilizer G (x : G ⧸ K)
          (Subgroup.quotientMapOfLE (by exact fixed_points_le_stabilizer_quotient H K x) q)
      map_smul' := by exact orbitCategoryHomOfFixedPoint_map_smul H K x }

/-- Evaluating the orbit map built from a fixed coset recovers that
fixed coset. -/
theorem orbitCategoryHomEvalOne_orbitCategoryHomOfFixedPoint (H K : O(G))
    (x : MulAction.fixedPoints (H : Subgroup G) (G ⧸ K)) :
    orbitCategoryHomEvalOne H K (orbitCategoryHomOfFixedPoint H K x) = x := by
  -- Compare the underlying cosets at the identity representative.
  apply Subtype.ext
  simp [orbitCategoryHomEvalOne, orbitCategoryHomOfFixedPoint,
    Subgroup.quotientMapOfLE_apply_mk, MulAction.ofQuotientStabilizer_mk]

/-- Rebuilding a morphism from its value on the identity coset gives back
that morphism. -/
theorem orbitCategoryHomOfFixedPoint_orbitCategoryHomEvalOne (H K : O(G))
    (α : H ⟶ K) :
    orbitCategoryHomOfFixedPoint H K (orbitCategoryHomEvalOne H K α) = α := by
  -- Compare the two equivariant maps on quotient representatives.
  refine MulActionHom.ext ?_
  intro q
  refine Quotient.inductionOn' q ?_
  intro g
  calc
    (orbitCategoryHomOfFixedPoint H K (orbitCategoryHomEvalOne H K α)).toFun (g : G ⧸ H)
        = g • α.toFun ((1 : G) : G ⧸ H) := by
          let x := orbitCategoryHomEvalOne H K α
          exact (congrArg (MulAction.ofQuotientStabilizer G (x : G ⧸ K))
            (Subgroup.quotientMapOfLE_apply_mk (fixed_points_le_stabilizer_quotient H K x) g)).trans
              (MulAction.ofQuotientStabilizer_mk G (x : G ⧸ K) g)
    -- Equivariance rewrites the original morphism on `gH` using its value on `1H`.
    _ = α.toFun (g • ((1 : G) : G ⧸ H)) := by
          exact (α.map_smul' g (((1 : G) : G ⧸ H))).symm
    _ = α.toFun (g : G ⧸ H) := by simp

/-- Evaluation at the identity coset gives a bijection from orbit-category morphisms to admissible
subconjugacy cosets, canonically realized as `H`-fixed cosets of `G ⧸ K`. -/
-- An equivariant map is determined by the image of the identity coset.
-- Surjectivity sends an admissible coset `γK` to the unique map
-- `gH ↦ gγK`; the fixed-coset condition is exactly what makes this formula well defined.
theorem orbitCategoryHomEvalOne_bijective (H K : O(G)) :
    Function.Bijective (orbitCategoryHomEvalOne H K) := by
  constructor
  · intro α β hαβ
    -- Evaluation at `1H` determines the whole morphism, so compare both reconstructions.
    calc
      α = orbitCategoryHomOfFixedPoint H K (orbitCategoryHomEvalOne H K α) := by
        symm
        exact orbitCategoryHomOfFixedPoint_orbitCategoryHomEvalOne H K α
      _ = orbitCategoryHomOfFixedPoint H K (orbitCategoryHomEvalOne H K β) := by
        rw [hαβ]
      _ = β := orbitCategoryHomOfFixedPoint_orbitCategoryHomEvalOne H K β
  · intro x
    -- The canonical orbit map attached to `x` evaluates back to `x`.
    exact ⟨orbitCategoryHomOfFixedPoint H K x,
      orbitCategoryHomEvalOne_orbitCategoryHomOfFixedPoint H K x⟩

/-- Evaluation at the identity coset identifies morphisms from `H` to `K` in the orbit
category with the `H`-fixed cosets of `G ⧸ K`, which are the cosets `γK` satisfying
`γ⁻¹ H γ ≤ K`. -/
noncomputable def orbitCategoryHomEquivFixedPoints (H K : O(G)) :
    (H ⟶ K) ≃ MulAction.fixedPoints (H : Subgroup G) (G ⧸ K) :=
  Equiv.ofBijective (orbitCategoryHomEvalOne H K) (orbitCategoryHomEvalOne_bijective H K)

/-- The equivalence sends an orbit-category morphism to its value at the identity coset. -/
-- Proof sketch: unfold `orbitCategoryHomEquivFixedPoints`; it was defined by applying
-- `Equiv.ofBijective` to `orbitCategoryHomEvalOne`.
theorem orbitCategoryHomEquivFixedPoints_apply (H K : O(G)) (α : H ⟶ K) :
    orbitCategoryHomEquivFixedPoints H K α = orbitCategoryHomEvalOne H K α := by
  -- The equivalence was defined with `orbitCategoryHomEvalOne` as its forward map.
  rfl

end Subgroup
