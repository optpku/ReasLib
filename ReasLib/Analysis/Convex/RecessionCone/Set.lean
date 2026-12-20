/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Basic.Real.Basic
public import ReasLib.Analysis.Convex.RecessionCone.Basic

/-!
# Recession directions and lineality of sets

A recession direction preserves a set under translation by each nonnegative
multiple. The lineality space consists of directions allowing translation by
every scalar multiple and is the intersection of the recession cone and its
negative under the ordered-module hypotheses. The module bundles these
constructions as a cone containing zero and a submodule, respectively. A set
is pointed when its lineality is trivial, and a pointed set has a pointed
recession cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.6.
-/

@[expose] public section

open scoped Pointwise

section RecessionCone

variable {R E : Type*}

/-- The recession cone of `P` consists of the directions `r` such
that every point of `P` remains in `P` after translation by any nonnegative `R`-multiple of `r`.
-/
def recessionCone (R : Type*) [Zero R] [LE R] {E : Type*} [Add E] [SMul R E]
    (P : Set E) : Set E :=
  Set.rayRecessionCone R P

/-- Membership in `recessionCone R P` unfolds to the defining nonnegative-ray condition. -/
theorem mem_recessionCone_iff
    [Zero R] [LE R] [Add E] [SMul R E]
    {P : Set E} {r : E} :
    r ∈ recessionCone R P ↔
      ∀ ⦃x : E⦄, x ∈ P → ∀ a : R, 0 ≤ a → x + a • r ∈ P :=
  Set.mem_rayRecessionCone_iff

/-- The zero vector is always a recession direction. -/
lemma zero_mem_recessionCone
    [Zero R] [LE R] [AddMonoid E] [SMulZeroClass R E]
    {P : Set E} :
    (0 : E) ∈ recessionCone R P :=
  Set.zero_mem_rayRecessionCone

section Pointed

variable [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid E] [Module R E]

/-- Recession directions are closed under nonnegative scalar multiplication. -/
lemma smul_mem_recessionCone
    {P : Set E} {r : E}
    (hr : r ∈ recessionCone R P) {a : R} (ha : 0 ≤ a) :
    a • r ∈ recessionCone R P :=
  Set.smul_mem_rayRecessionCone hr ha

/-- Every vector in a pointed cone is a recession direction of its sum with any set. -/
theorem PointedCone.subset_recessionCone_add (C : PointedCone R E) (Q : Set E) :
    (C : Set E) ⊆ recessionCone R (Q + (C : Set E)) := by
  intro r hr
  rw [mem_recessionCone_iff]
  intro x hx a ha
  rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
  exact Set.mem_add.mpr ⟨y, hy, z + a • r, C.add_mem hz (C.smul_mem ha hr),
    (add_assoc y z (a • r)).symm⟩

/-- The recession directions of `P` form a convex cone containing zero, bundled as a
Mathlib `PointedCone` with no requirement of trivial lineality. -/
def recessionPointedCone
    (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {E : Type*} [AddCommMonoid E] [Module R E] (P : Set E) : PointedCone R E :=
  Set.rayRecessionPointedCone R P

end Pointed

/-- The sum of a recession direction and a nonnegative multiple of another recession
direction is a recession direction. -/
lemma recessionCone_add_smul_mem
    [AddCommMonoid E] [Module ℝ E] (P : Set E)
    {r s : E} (hr : r ∈ recessionCone ℝ P) (hs : s ∈ recessionCone ℝ P)
    {a : ℝ} (ha : 0 ≤ a) :
    r + a • s ∈ recessionCone ℝ P :=
  (recessionPointedCone ℝ P).add_mem hr (smul_mem_recessionCone hs ha)

end RecessionCone

section LinealitySpace

variable {R E : Type*}

/-- The lineality space of `P` consists of the directions `r` such
that every point of `P` remains in `P` after translation by any `R`-multiple of `r`. -/
def linealitySpace (R : Type*) {E : Type*} [Add E] [SMul R E] (P : Set E) : Set E :=
  {r : E | ∀ ⦃x : E⦄, x ∈ P → ∀ a : R, x + a • r ∈ P}

/-- Membership in `linealitySpace R P` unfolds to the defining all-scalars translation condition.
-/
theorem mem_linealitySpace_iff
    [Add E] [SMul R E]
    {P : Set E} {r : E} :
    r ∈ linealitySpace R P ↔
      ∀ ⦃x : E⦄, x ∈ P → ∀ a : R, x + a • r ∈ P := by
  rfl

/-- The zero vector always belongs to the lineality space. -/
lemma zero_mem_linealitySpace
    [Zero R] [AddMonoid E] [SMulZeroClass R E]
    {P : Set E} :
    (0 : E) ∈ linealitySpace R P := by
  rw [mem_linealitySpace_iff]
  intro x hx a
  have hx0 : x + (0 : E) ∈ P := by
    simpa [add_zero] using hx
  simpa [smul_zero] using hx0

/-- A set is pointed when its lineality space is exactly `{0}`. -/
def is_pointed (R : Type*) {E : Type*} [Add E] [SMul R E] [Zero E] (P : Set E) : Prop :=
  linealitySpace R P = ({0} : Set E)

/-- A set is pointed exactly when its lineality space is the singleton consisting of zero. -/
theorem is_pointed_iff
    [Add E] [SMul R E] [Zero E]
    {P : Set E} :
    is_pointed R P ↔ linealitySpace R P = ({0} : Set E) := by
  rfl

/-- `is_pointed` means that no nonzero vector lies in the lineality space. -/
theorem is_pointed_iff_eq_zero_of_mem_linealitySpace
    [Zero R] [AddMonoid E] [SMulZeroClass R E]
    {P : Set E} :
    is_pointed R P ↔ ∀ r : E, r ∈ linealitySpace R P → r = 0 := by
  constructor
  · intro hP r hr
    rw [is_pointed_iff] at hP
    have hr_zero : r ∈ ({0} : Set E) := by
      rw [← hP]
      exact hr
    simpa using hr_zero
  · intro hzero
    rw [is_pointed_iff]
    ext r
    constructor
    · intro hr
      rw [Set.mem_singleton_iff]
      exact hzero r hr
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      rw [hr]
      exact zero_mem_linealitySpace

/-- The lineal submodule of a cone consists of the directions along which every scalar
translate of each point stays in the cone. -/
theorem PointedCone.coe_lineal_eq_linealitySpace
    [Ring R] [LinearOrder R] [IsOrderedRing R] [AddCommGroup E] [Module R E]
    (K : PointedCone R E) :
    (K.lineal : Set E) = linealitySpace R (K : Set E) := by
  ext r
  change r ∈ K.lineal ↔ r ∈ linealitySpace R (K : Set E)
  rw [PointedCone.mem_lineal, mem_linealitySpace_iff]
  constructor
  · rintro ⟨hr, hneg⟩ x hx a
    change x + a • r ∈ K
    by_cases ha : 0 ≤ a
    · exact K.add_mem hx (K.smul_mem ha hr)
    · have hneg_a : 0 ≤ -a := neg_nonneg.mpr (le_of_not_ge ha)
      simpa only [neg_smul, smul_neg, neg_neg] using K.add_mem hx (K.smul_mem hneg_a hneg)
  · intro hr
    exact ⟨by simpa using hr K.zero_mem 1, by simpa using hr K.zero_mem (-1)⟩

end LinealitySpace

section RecessionNeg

variable {R E : Type*} [Zero R] [LE R]
variable [AddCommGroup E] [SMul R E]

/-- Membership in the pointwise negation of the recession cone means that the opposite vector
is a recession direction. -/
lemma mem_neg_recessionCone_iff
    {P : Set E} {r : E} :
    r ∈ -recessionCone R P ↔ -r ∈ recessionCone R P := by
  simp

end RecessionNeg

section RecessionLinealityBridge

variable {R E : Type*} [LinearOrder R] [Ring R] [IsOrderedRing R]
variable [AddCommGroup E] [Module R E]

/-- The lineality space of `P` is the intersection of its recession
cone with the negative of its recession cone. -/
theorem linealitySpace_eq_recessionCone_inter_neg
    (P : Set E) :
    linealitySpace R P = recessionCone R P ∩ -recessionCone R P := by
  ext r
  constructor
  · intro hr
    rw [Set.mem_inter_iff]
    rw [mem_linealitySpace_iff] at hr
    constructor
    · rw [mem_recessionCone_iff]
      intro x hx a ha
      exact hr hx a
    · rw [mem_neg_recessionCone_iff, mem_recessionCone_iff]
      intro x hx a ha
      simpa [smul_neg, neg_smul] using hr hx (-a)
  · intro hr
    rw [Set.mem_inter_iff] at hr
    rw [mem_linealitySpace_iff]
    have hr_pos : r ∈ recessionCone R P := hr.1
    have hr_neg : -r ∈ recessionCone R P := by
      rw [← mem_neg_recessionCone_iff]
      exact hr.2
    rw [mem_recessionCone_iff] at hr_pos hr_neg
    intro x hx a
    by_cases ha : 0 ≤ a
    · exact hr_pos hx a ha
    · have hneg : 0 ≤ -a := le_of_lt (neg_pos.mpr (lt_of_not_ge ha))
      simpa [smul_neg, neg_smul] using hr_neg hx (-a) hneg

end RecessionLinealityBridge

section LinealitySubmodule

variable {R E : Type*} [LinearOrder R] [Ring R] [IsOrderedRing R]
variable [AddCommGroup E] [Module R E]

/-- The lineality directions of `P` form the lineal submodule of its recession cone. -/
noncomputable def linealitySubmodule (R : Type*) [LinearOrder R] [Ring R] [IsOrderedRing R]
    {E : Type*} [AddCommGroup E] [Module R E] (P : Set E) : Submodule R E :=
  (recessionPointedCone R P).lineal

/-- A vector belongs to the lineality submodule exactly when it belongs to the lineality space. -/
theorem mem_linealitySubmodule_iff
    {P : Set E} {r : E} :
    r ∈ linealitySubmodule R P ↔ r ∈ linealitySpace R P := by
  change r ∈ (recessionPointedCone R P).lineal ↔ r ∈ linealitySpace R P
  rw [PointedCone.mem_lineal, linealitySpace_eq_recessionCone_inter_neg, Set.mem_inter_iff,
    mem_neg_recessionCone_iff]
  change (r ∈ recessionCone R P ∧ -r ∈ recessionCone R P) ↔
    (r ∈ recessionCone R P ∧ -r ∈ recessionCone R P)
  rfl

/-- A linear equivalence carries the lineality submodule of a set to the lineality
submodule of its image. -/
theorem linealitySubmodule_image_linearEquiv {F : Type*} [AddCommGroup F] [Module R F]
    (e : E ≃ₗ[R] F) (P : Set E) :
    linealitySubmodule R (e '' P) = (linealitySubmodule R P).map e.toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv, mem_linealitySubmodule_iff, mem_linealitySpace_iff,
    mem_linealitySubmodule_iff, mem_linealitySpace_iff]
  constructor
  · intro hx y hy a
    have hy' : e y ∈ e '' P := ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzEq⟩ := hx hy' a
    have hshift : z = y + a • e.symm x := by
      apply e.injective
      simpa only [e.map_add, e.map_smul, e.apply_symm_apply] using hzEq
    exact hshift ▸ hz
  · intro hx y hy a
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z + a • e.symm x, hx hz a, by simp only [e.map_add, e.map_smul, e.apply_symm_apply]⟩

/-- The lineality submodule of a pointed set is trivial. -/
theorem linealitySubmodule_eq_bot_of_pointed
    {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP_pointed : is_pointed ℝ P) :
    linealitySubmodule ℝ P = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro r hr
  exact (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hP_pointed) r
    (mem_linealitySubmodule_iff.mp hr)

/-- The underlying set of the lineality submodule is the lineality space. -/
@[simp] theorem coe_linealitySubmodule
    (P : Set E) :
    (linealitySubmodule R P : Set E) = linealitySpace R P := by
  ext r
  exact mem_linealitySubmodule_iff

end LinealitySubmodule

variable {n : ℕ}

/-- A vector of a cone that contains its negative is a lineality
direction. -/
lemma mem_linealitySpace_of_mem_cone_and_neg
    {C : Set (Fin n → ℝ)}
    (hC_cone : ∃ K : PointedCone ℝ (Fin n → ℝ), (K : Set (Fin n → ℝ)) = C)
    {x : Fin n → ℝ}
    (hx : x ∈ C)
    (hnegx : -x ∈ C) :
    x ∈ linealitySpace ℝ C := by
  rcases hC_cone with ⟨K, rfl⟩
  rw [← PointedCone.coe_lineal_eq_linealitySpace K]
  exact PointedCone.mem_lineal.mpr ⟨hx, hnegx⟩

/-- Pointedness forces a cone vector whose negative is also in the cone
to vanish. -/
lemma eq_zero_of_mem_pointedCone_and_neg
    {C : Set (Fin n → ℝ)}
    (hC_cone : ∃ K : PointedCone ℝ (Fin n → ℝ), (K : Set (Fin n → ℝ)) = C)
    (hC_pointed : is_pointed ℝ C)
    {x : Fin n → ℝ}
    (hx : x ∈ C)
    (hnegx : -x ∈ C) :
    x = 0 := by
  -- Convert the two-sided cone membership into the lineality criterion for pointedness.
  exact (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hC_pointed) x
    (mem_linealitySpace_of_mem_cone_and_neg hC_cone hx hnegx)

open scoped Pointwise BigOperators Matrix

section

variable {n : ℕ}

/-- A lineality direction of `recessionCone P` is already a lineality direction of `P`. -/
lemma mem_linealitySpace_of_mem_linealitySpace_recessionCone
    {P : Set (Fin n → ℝ)} {d : Fin n → ℝ}
    (hd : d ∈ linealitySpace ℝ (recessionCone ℝ P)) :
    d ∈ linealitySpace ℝ P := by
  rw [linealitySpace_eq_recessionCone_inter_neg]
  constructor
  · have hd_rec :=
      (mem_linealitySpace_iff.mp hd) (zero_mem_recessionCone : (0 : Fin n → ℝ) ∈ recessionCone ℝ P)
        1
    simpa using hd_rec
  · rw [mem_neg_recessionCone_iff]
    have hneg_rec :=
      (mem_linealitySpace_iff.mp hd) (zero_mem_recessionCone : (0 : Fin n → ℝ) ∈ recessionCone ℝ P)
        (-1)
    simpa using hneg_rec

/-- Taking the recession cone does not change the lineality space. -/
lemma linealitySpace_recessionCone_eq
    (P : Set (Fin n → ℝ)) :
    linealitySpace ℝ (recessionCone ℝ P) = linealitySpace ℝ P := by
  ext d
  constructor
  · -- A lineality direction of the recession Conic.cone ℝ is already lineal for the ambient set.
    exact mem_linealitySpace_of_mem_linealitySpace_recessionCone
  · intro hd
    rw [mem_linealitySpace_iff] at hd ⊢
    intro r hr a
    rw [mem_recessionCone_iff] at hr ⊢
    intro x hx b hb
    have hxd : x + (b * a) • d ∈ P := hd hx (b * a)
    have hsum : x + (b * a) • d + b • r ∈ P := hr hxd b hb
    -- Reassociate the two translated directions into the target recession-Conic.cone ℝ normal form.
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc, add_assoc, add_left_comm, add_comm]
      using hsum

/-- If `P` is pointed, then `recessionCone P` is pointed as well. -/
lemma recessionCone_pointed_of_pointed
    {P : Set (Fin n → ℝ)}
    (hP_pointed : is_pointed ℝ P) :
    is_pointed ℝ (recessionCone ℝ P) := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro d hd
  have hdP : d ∈ linealitySpace ℝ P :=
    mem_linealitySpace_of_mem_linealitySpace_recessionCone hd
  exact (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hP_pointed) d hdP

/-- if two recession directions sum to a lineality direction, then each
summand is already lineal. -/
lemma mem_linealitySpace_of_mem_recessionCone_add
    {P : Set (Fin n → ℝ)} {u v : Fin n → ℝ}
    (hu : u ∈ recessionCone ℝ P)
    (hv : v ∈ recessionCone ℝ P)
    (huv : u + v ∈ linealitySpace ℝ P) :
    u ∈ linealitySpace ℝ P := by
  rw [linealitySpace_eq_recessionCone_inter_neg] at huv ⊢
  refine ⟨hu, ?_⟩
  have hneg_sum : -(u + v) ∈ recessionCone ℝ P := huv.2
  -- Add the known recession direction `v` back to the negated sum to recover `-u`.
  have hneg_u : -u = -(u + v) + v := by
    abel
  rw [mem_neg_recessionCone_iff]
  change -u ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ))
  rw [hneg_u]
  change -(u + v) ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ)) at hneg_sum
  change v ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ)) at hv
  exact add_mem
    hneg_sum hv

end
