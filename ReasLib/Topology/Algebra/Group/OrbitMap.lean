/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.CompactOpen
public import ReasLib.Algebra.Group.Action.QuotientHom

/-!
# Equivariant orbit maps from a coset space

For a subgroup `H` of a discrete group `G` acting on `X`, evaluation at the
identity coset identifies continuous equivariant maps from `G ⧸ H` to `X`
with the `H`-fixed points of `X`. Its inverse sends a fixed point `x` to
the orbit map `gH ↦ g • x`.

If each element of `G` acts continuously, this equivalence is a homeomorphism
for the compact-open topology on the mapping space and the subspace topology
on the fixed points.
-/

@[expose] public section

open QuotientGroup Topology

variable {G : Type*} [Group G] {H : Subgroup G}
variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- The left coset space of a subgroup of a discrete group is discrete, since the subgroup is open. -/
instance QuotientGroup.instDiscreteTopologyOfDiscrete [TopologicalSpace G] [DiscreteTopology G]
    (H : Subgroup G) : DiscreteTopology (G ⧸ H) :=
  QuotientGroup.discreteTopology (isOpen_discrete (H : Set G))

namespace MulAction

/-- The compact-open space of continuous `G`-equivariant maps from `G ⧸ H` to `X`. -/
abbrev EquivariantContinuousOrbitMap [TopologicalSpace G] (H : Subgroup G)
    (X : Type*) [TopologicalSpace X] [MulAction G X] :=
  {f : C(G ⧸ H, X) // ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q}

/-- The orbit map `gH ↦ g • x` is continuous when `G` is discrete, since then `G ⧸ H`
is discrete. -/
theorem continuous_fixedPointsOrbitMap [TopologicalSpace G] [DiscreteTopology G]
    (x : fixedPoints H X) : Continuous (fixedPointsOrbitMap x) :=
  continuous_of_discreteTopology

/-- Evaluation of the orbit-map family at a fixed coset is continuous in the fixed point
when each scalar action on `X` is continuous. -/
theorem continuous_fixedPointsOrbitMap_eval [ContinuousConstSMul G X] (q : G ⧸ H) :
    Continuous fun x : fixedPoints H X => fixedPointsOrbitMap x q := by
  -- On a representative `g`, evaluation is the restriction of `x ↦ g • x`.
  refine Quotient.inductionOn' q ?_
  intro g
  simpa only [fixedPointsOrbitMap_apply_mk, Function.comp_def] using
    (continuous_const_smul g).comp (continuous_subtype_val (p := (· ∈ fixedPoints H X)))

namespace EquivariantContinuousOrbitMap

variable [TopologicalSpace G]

/-- The value of a continuous `G`-equivariant map at the identity coset is an `H`-fixed point
of `X`, since each element of `H` fixes the identity coset. -/
theorem evalOne_mem_fixedPoints (f : EquivariantContinuousOrbitMap H X) :
    f.1 ((1 : G) : G ⧸ H) ∈ fixedPoints H X := by
  rw [mem_fixedPoints]
  intro h
  have hh : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    simpa using
      (QuotientGroup.eq.mpr (show ((h : G)⁻¹ * 1) ∈ H by
        simpa only [mul_one] using H.inv_mem h.2) :
          ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H))
  calc
    (h : G) • f.1 ((1 : G) : G ⧸ H) = f.1 ((h : G) • ((1 : G) : G ⧸ H)) :=
      (f.2 (h : G) ((1 : G) : G ⧸ H)).symm
    _ = f.1 ((1 : G) : G ⧸ H) := by rw [hh]

/-- Evaluation at the identity coset sends an equivariant continuous map to its corresponding
`H`-fixed point. -/
def evalOne (f : EquivariantContinuousOrbitMap H X) : fixedPoints H X :=
  ⟨f.1 ((1 : G) : G ⧸ H), evalOne_mem_fixedPoints f⟩

/-- Evaluation at the identity coset is continuous on the equivariant mapping space, by
restricting evaluation on the compact-open space and taking values in the fixed-point subspace. -/
theorem continuous_evalOne : Continuous (evalOne : EquivariantContinuousOrbitMap H X →
    fixedPoints H X) :=
  ((continuous_eval_const ((1 : G) : G ⧸ H)).comp continuous_subtype_val).subtype_mk
    evalOne_mem_fixedPoints

variable [DiscreteTopology G]

/-- For a discrete group, an `H`-fixed point determines the continuous `G`-equivariant map
`gH ↦ g • x`. -/
def ofFixedPoint (x : fixedPoints H X) : EquivariantContinuousOrbitMap H X :=
  ⟨⟨fixedPointsOrbitMap x, continuous_fixedPointsOrbitMap x⟩, fixedPointsOrbitMap_map_smul x⟩

/-- Evaluating the orbit map attached to an `H`-fixed point recovers that point. -/
theorem evalOne_ofFixedPoint (x : fixedPoints H X) : evalOne (ofFixedPoint x) = x := by
  apply Subtype.ext
  exact fixedPointsOrbitMap_apply_one x

/-- A continuous equivariant map is recovered by taking the orbit map of its value at the
identity coset, since every coset is a translate of the identity coset. -/
theorem ofFixedPoint_evalOne (f : EquivariantContinuousOrbitMap H X) :
    ofFixedPoint (evalOne f) = f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro q
  refine Quotient.inductionOn' q ?_
  intro g
  calc
    (ofFixedPoint (evalOne f)).1 (g : G ⧸ H) = g • f.1 ((1 : G) : G ⧸ H) :=
      fixedPointsOrbitMap_apply_mk (evalOne f) g
    _ = f.1 (g • ((1 : G) : G ⧸ H)) := (f.2 g ((1 : G) : G ⧸ H)).symm
    _ = f.1 (g : G ⧸ H) := by simp

/-- For a discrete group, evaluation at the identity coset is an equivalence between
continuous equivariant maps `G ⧸ H → X` and `H`-fixed points of `X`. -/
noncomputable def equivFixedPoints : EquivariantContinuousOrbitMap H X ≃ fixedPoints H X where
  toFun := evalOne
  invFun := ofFixedPoint
  left_inv := ofFixedPoint_evalOne
  right_inv := evalOne_ofFixedPoint

/-- For a discrete group acting by continuous maps, the orbit-map construction is continuous
from the `H`-fixed point space into the compact-open equivariant mapping space. -/
theorem continuous_ofFixedPoint [ContinuousConstSMul G X] :
    Continuous (ofFixedPoint : fixedPoints H X → EquivariantContinuousOrbitMap H X) := by
  -- Continuity at each coset gives continuity into the product function space.
  have hfun : Continuous fun x : fixedPoints H X => fixedPointsOrbitMap x :=
    continuous_pi fun q ↦ continuous_fixedPointsOrbitMap_eval q
  -- The product and compact-open topologies agree for the discrete domain.
  have hcont : Continuous fun x : fixedPoints H X =>
      ContinuousMap.homeoFnOfDiscrete.symm (fixedPointsOrbitMap x) :=
    ContinuousMap.homeoFnOfDiscrete.symm.continuous.comp hfun
  exact hcont.subtype_mk fixedPointsOrbitMap_map_smul

/-- For a discrete group acting by continuous maps, evaluation at the identity coset gives
a homeomorphism from the compact-open space of continuous equivariant maps `G ⧸ H → X`
to the `H`-fixed point subspace of `X`. -/
noncomputable def homeomorphFixedPoints [ContinuousConstSMul G X] :
    EquivariantContinuousOrbitMap H X ≃ₜ fixedPoints H X where
  toEquiv := equivFixedPoints
  continuous_toFun := continuous_evalOne
  continuous_invFun := continuous_ofFixedPoint

/-- The homeomorphism sends an equivariant continuous map to its value at the identity coset,
viewed as an `H`-fixed point. -/
@[simp] theorem homeomorphFixedPoints_apply [ContinuousConstSMul G X]
    (f : EquivariantContinuousOrbitMap H X) : homeomorphFixedPoints f = evalOne f :=
  rfl

end EquivariantContinuousOrbitMap
end MulAction
