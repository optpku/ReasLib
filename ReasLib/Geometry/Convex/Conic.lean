/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import ReasLib.LinearAlgebra.LinearIndependent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conic combinations and generated cones

A conic combination is a finite sum with nonnegative coefficients. The generated
cone of a set is its pointed cone hull, whose elements are exactly the conic
combinations of elements of the set. The empty set generates the origin, and a
singleton generates the ray of nonnegative multiples of its vector.

Over the reals, linear dependence lets one shorten a conic representation.
In finite dimension this bounds the number of generators needed by the ambient
dimension. There is also a shortening result that preserves an optimal linear
cost on the coefficient vector.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/


@[expose] public section
namespace Conic

section ConicCombination

variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid E] [Module R E]

/-- A vector is a conic combination of a finite family of vectors
when it is a finite nonnegative linear combination of that family. -/
def IsConicCombination (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {E : Type*} [AddCommMonoid E] [Module R E] {q : ℕ} (x : E) (r : Fin q → E) : Prop :=
  ∃ coeff : Fin q → R, (∀ j, 0 ≤ coeff j) ∧ x = ∑ j, coeff j • r j

/-- A convenient expansion of `IsConicCombination`. -/
theorem isConicCombination_iff {q : ℕ} {x : E} {r : Fin q → E} :
    IsConicCombination R x r ↔
      ∃ coeff : Fin q → R, (∀ j, 0 ≤ coeff j) ∧ x = ∑ j, coeff j • r j :=
  Iff.rfl

namespace PointedCone

/-- In the canonical pointed cone every conic combination of
members of the cone stays in the cone. -/
theorem conicCombination_mem {q : ℕ} {C : PointedCone R E} {r : Fin q → E} {x : E}
    (hr : ∀ j, r j ∈ C) (hx : IsConicCombination R x r) :
    x ∈ C := by
  rcases hx with ⟨coeff, hcoeff_nonneg, hsum⟩
  have hterm : ∀ j : Fin q, coeff j • r j ∈ C := by
    intro j
    exact PointedCone.smul_mem C (hcoeff_nonneg j) (hr j)
  have hsum_mem : ∑ j, coeff j • r j ∈ C := by
    exact Submodule.sum_mem C fun j _ ↦ hterm j
  simpa [hsum] using hsum_mem

end PointedCone

/-- a single nonnegative multiple admits a singleton
conic-combination witness. -/
theorem isConicCombination_singleton {r : E} {a : R} (ha : 0 ≤ a) :
    IsConicCombination R (a • r) ![r] := by
  refine ⟨![a], ?_, ?_⟩
  · intro j
    fin_cases j
    simpa using ha
  · simp

/-- a two-term nonnegative linear combination is a conic
combination of the corresponding two-element family. -/
theorem isConicCombination_pair {x y : E} {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsConicCombination R (a • x + b • y) ![x, y] := by
  refine ⟨![a, b], ?_, ?_⟩
  · intro j
    fin_cases j
    · simpa using ha
    · simpa using hb
  · simp [Fin.sum_univ_two]

/-- nonnegative scaling preserves a conic-combination witness
over the same source family. -/
theorem IsConicCombination.smul {q : ℕ} {x : E} {r : Fin q → E}
    (hx : IsConicCombination R x r) {a : R} (ha : 0 ≤ a) :
    IsConicCombination R (a • x) r := by
  rcases hx with ⟨coeff, hcoeff_nonneg, hsum⟩
  refine ⟨fun j ↦ a * coeff j, ?_, ?_⟩
  · intro j
    exact mul_nonneg ha (hcoeff_nonneg j)
  · calc
      a • x = a • ∑ j, coeff j • r j := by simp [hsum]
      _ = ∑ j, a • (coeff j • r j) := by rw [Finset.smul_sum]
      _ = ∑ j, (a * coeff j) • r j := by
            congr with j
            rw [smul_smul]

end ConicCombination

section Cone

variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid E] [Module R E]

/-- A set is a cone when it contains `0` and is closed under
nonnegative scalar multiplication. -/
class IsCone (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {E : Type*} [AddCommMonoid E] [Module R E] (C : Set E) : Prop where
  zero_mem : (0 : E) ∈ C
  smul_mem {x : E} (hx : x ∈ C) {a : R} (ha : 0 ≤ a) : a • x ∈ C

/-- Closure under nonnegative scalar multiplication in a cone. -/
theorem IsCone.smul_mem' {C : Set E} [hC : IsCone R C] {x : E} (hx : x ∈ C) {a : R}
    (ha : 0 ≤ a) :
    a • x ∈ C :=
  hC.smul_mem hx ha

instance (C : PointedCone R E) : IsCone R (C : Set E) where
  zero_mem := Submodule.zero_mem C
  smul_mem {_} hx {_} ha := PointedCone.smul_mem C ha hx

/-- The cone generated by a set is the set of all finite conic
combinations of vectors from that set. This construction is implemented by the canonical pointed-cone hull. -/
abbrev cone (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {E : Type*} [AddCommMonoid E] [Module R E] (S : Set E) : Set E :=
  PointedCone.hull R S

/-- The cone generated by the range of a finite family of vectors. -/
abbrev finitelyGeneratedCone {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommMonoid E] [Module R E] {q : ℕ} (rays : Fin q → E) : Set E :=
  cone R (Set.range rays)

/-- Membership in the generated cone is membership as a conic combination of finitely many source
vectors. -/
theorem mem_cone_iff {S : Set E} {x : E} :
    x ∈ cone R S ↔
      ∃ q : ℕ, ∃ r : Fin q → E, (∀ j, r j ∈ S) ∧ IsConicCombination R x r := by
  constructor
  · intro hx
    change x ∈ PointedCone.hull R S at hx
    rw [PointedCone.mem_hull_set] at hx
    rcases hx with ⟨c, hc_source, hc_nonneg, hsum⟩
    let e : c.support ≃ Fin c.support.card := Finset.equivFin c.support
    refine ⟨c.support.card, fun i ↦ (e.symm i : E), ?_, ?_⟩
    · intro i
      exact hc_source (e.symm i).2
    · refine ⟨fun i ↦ c (e.symm i), ?_, ?_⟩
      · intro i
        exact hc_nonneg _
      · calc
          x = c.sum (fun m r ↦ r • m) := hsum.symm
          _ = ∑ j : c.support, c j • (j : E) := by
                rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
          _ = ∑ i : Fin c.support.card, c (e.symm i) • (e.symm i : E) := by
                exact
                  Fintype.sum_equiv e
                    (fun j : c.support ↦ c j • (j : E))
                    (fun i : Fin c.support.card ↦ c (e.symm i) • (e.symm i : E))
                    (fun j ↦ by simp)
  · rintro ⟨q, r, hr_source, hxcomb⟩
    change x ∈ PointedCone.hull R S
    exact PointedCone.conicCombination_mem (fun j ↦ PointedCone.subset_hull (hr_source j)) hxcomb

/-- Every source vector belongs to the cone it generates. -/
theorem subset_cone (S : Set E) : S ⊆ cone R S :=
  PointedCone.subset_hull

/-- the zero vector belongs to every generated cone. -/
theorem cone_zero_mem {S : Set E} : (0 : E) ∈ cone R S := by
  change (0 : E) ∈ PointedCone.hull R S
  exact Submodule.zero_mem _

/-- a conic combination of vectors already lying in `cone R S`
still lies in `cone R S`. -/
theorem cone_conicCombination_mem {S : Set E} {q : ℕ} {r : Fin q → E} {x : E}
    (hr : ∀ j, r j ∈ cone R S) (hx : IsConicCombination R x r) :
    x ∈ cone R S := by
  change x ∈ PointedCone.hull R S
  exact PointedCone.conicCombination_mem hr hx

/-- generated cones are closed under nonnegative scaling. -/
theorem cone_smul_mem {S : Set E} {x : E} (hx : x ∈ cone R S) {a : R} (ha : 0 ≤ a) :
    a • x ∈ cone R S := by
  change a • x ∈ PointedCone.hull R S
  exact PointedCone.smul_mem (PointedCone.hull R S) ha hx

/-- Every generated cone is a cone in the textbook sense. -/
instance (S : Set E) : IsCone R (cone R S) := inferInstance

/-- Every generated cone is a convex subset of the ambient module. -/
theorem cone_convex (S : Set E) :
    Convex R (cone R S) := by
  simpa using PointedCone.convex (PointedCone.hull R S)

/-- The generated cone is the least generated cone containing the source set. -/
theorem cone_min {S T : Set E} (hST : S ⊆ cone R T) :
    cone R S ⊆ cone R T := by
  change PointedCone.hull R S ≤ PointedCone.hull R T
  exact Submodule.span_le.2 hST

/-- The textbook convention `cone R ∅ = {0}` is built into the generated-cone definition. -/
theorem cone_empty : cone R (∅ : Set E) = ({0} : Set E) := by
  ext x
  constructor
  · intro hx
    rcases mem_cone_iff.1 hx with ⟨q, r, hr, hxr⟩
    rcases hxr with ⟨coeff, hcoeff, hsum⟩
    have hq : q = 0 := by
      cases q with
      | zero =>
          rfl
      | succ q' =>
          have : r 0 ∈ (∅ : Set E) := hr 0
          simp at this
    subst hq
    simpa using hsum
  · rintro rfl
    exact cone_zero_mem

end Cone

section RealCombinations

open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Drop zero coefficients from a nonnegative sum and reindex to obtain positive coefficients. -/
lemma exists_pos_sum_smul_of_nonneg {m : Nat}
    {S : Set E} {y : E}
    (s : Fin m → E) (c : Fin m → Real)
    (hs : ∀ i, s i ∈ S) (hc : ∀ i, 0 ≤ c i)
    (hsum : y = ∑ i, c i • s i) :
    ∃ (m' : Nat) (s' : Fin m' → E) (c' : Fin m' → Real),
      (∀ i, s' i ∈ S) ∧ (∀ i, 0 < c' i) ∧ y = ∑ i, c' i • s' i := by
  classical
  let support := Finset.univ.filter (fun i : Fin m => c i ≠ 0)
  let e : support ≃ Fin support.card := support.equivFin
  refine ⟨support.card, fun j => s (e.symm j), fun j => c (e.symm j),
    fun j => hs (e.symm j), ?_, ?_⟩
  · intro j
    exact lt_of_le_of_ne (hc (e.symm j)) (Ne.symm (Finset.mem_filter.mp (e.symm j).2).2)
  · calc
      y = ∑ i, c i • s i := hsum
      _ = ∑ i ∈ support, c i • s i := by
        symm
        apply Finset.sum_filter_of_ne
        intro i _ hi
        exact fun h => hi (by simp [h])
      _ = ∑ i : support, c i • s i := (Finset.sum_coe_sort support _).symm
      _ = ∑ j, c (e.symm j) • s (e.symm j) :=
        (Equiv.sum_comp e.symm (fun i : support => c i • s i)).symm

/-- Remove a zero coefficient from a nonnegative sum and shorten the index set. -/
lemma exists_shorter_sum_smul_of_coeff_eq_zero {m : Nat}
    {T : Set E} {y : E}
    (s : Fin (m + 1) → E) (c : Fin (m + 1) → Real)
    (hs : ∀ i, s i ∈ T) (hc : ∀ i, 0 ≤ c i)
    (hsum : y = ∑ i, c i • s i) (i0 : Fin (m + 1)) (hci0 : c i0 = 0) :
    ∃ (s' : Fin m → E) (c' : Fin m → Real),
      (∀ j, s' j ∈ T) ∧ (∀ j, 0 ≤ c' j) ∧ y = ∑ j, c' j • s' j := by
  refine ⟨s ∘ i0.succAbove, c ∘ i0.succAbove, fun j => hs _, fun j => hc _, ?_⟩
  rw [hsum, Fin.sum_univ_succAbove (fun i => c i • s i) i0]
  simp [hci0]

/-- Eliminate one generator from a positive conic combination under linear dependence. -/
lemma exists_shorter_sum_smul_of_not_linearIndependent {m : Nat}
    {T : Set E} {y : E}
    (s : Fin (m + 1) → E) (c : Fin (m + 1) → Real)
    (hs : ∀ i, s i ∈ T) (hc : ∀ i, 0 < c i)
    (hsum : y = ∑ i, c i • s i) (hlin : ¬ LinearIndependent Real s) :
    ∃ (s' : Fin m → E) (c' : Fin m → Real),
      (∀ j, s' j ∈ T) ∧ (∀ j, 0 ≤ c' j) ∧ y = ∑ j, c' j • s' j := by
  classical
  obtain ⟨μ, hμsum, hμpos⟩ :=
    exists_linear_relation_sum_smul_eq_zero_exists_pos (s := s) hlin
  let P : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => 0 < μ i)
  have hPne : P.Nonempty := by
    rcases hμpos with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp [P, hi]
  obtain ⟨i0, hi0P, hmin⟩ := Finset.exists_min_image P (fun i => c i / μ i) hPne
  have hμi0 : 0 < μ i0 := (Finset.mem_filter.mp hi0P).2
  have hμi0_ne : μ i0 ≠ 0 := ne_of_gt hμi0
  let lam : Real := c i0 / μ i0
  let c1 : Fin (m + 1) → Real := fun i => c i - lam * μ i
  have hlamnonneg : 0 ≤ lam := by
    exact div_nonneg (le_of_lt (hc i0)) (le_of_lt hμi0)
  have hci0 : c1 i0 = 0 := by
    have hmul : (c i0 / μ i0) * μ i0 = c i0 :=
      div_mul_cancel₀ _ hμi0_ne
    have hmul' : lam * μ i0 = c i0 := by
      simpa [lam] using hmul
    simp [c1, hmul']
  have hc1 : ∀ i, 0 ≤ c1 i := by
    intro i
    by_cases hμpos_i : 0 < μ i
    · have hi : i ∈ P := by
        simp [P, hμpos_i]
      have hmin_i : lam ≤ c i / μ i := hmin i hi
      have hle : lam * μ i ≤ c i := (le_div_iff₀ hμpos_i).1 hmin_i
      exact sub_nonneg_of_le hle
    · have hμle : μ i ≤ 0 := le_of_not_gt hμpos_i
      have hterm : 0 ≤ -lam * μ i := by
        have : 0 ≤ lam * (-μ i) := mul_nonneg hlamnonneg (neg_nonneg.mpr hμle)
        simpa [mul_comm, mul_left_comm, mul_assoc, mul_neg, neg_mul] using this
      have hc_nonneg : 0 ≤ c i := le_of_lt (hc i)
      have : 0 ≤ c i + (-lam * μ i) := add_nonneg hc_nonneg hterm
      simpa [c1, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using this
  have hsum_c1 : y = ∑ i, c1 i • s i := by
    have hsum_expand :
        ∑ i, c i • s i = ∑ i, c1 i • s i + lam • ∑ i, μ i • s i := by
      calc
        ∑ i, c i • s i = ∑ i, (c1 i + lam * μ i) • s i := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [c1, sub_eq_add_neg, add_comm, add_left_comm]
        _ = ∑ i, c1 i • s i + ∑ i, (lam * μ i) • s i := by
          simp [add_smul, Finset.sum_add_distrib]
        _ = ∑ i, c1 i • s i + lam • ∑ i, μ i • s i := by
          have hmul :
              ∑ i, (lam * μ i) • s i = lam • ∑ i, μ i • s i := by
            calc
              ∑ i, (lam * μ i) • s i = ∑ i, lam • (μ i • s i) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                simp [mul_smul]
              _ = lam • ∑ i, μ i • s i := by
                simp [Finset.smul_sum]
          simp [hmul]
    calc
      y = ∑ i, c i • s i := hsum
      _ = ∑ i, c1 i • s i + lam • ∑ i, μ i • s i := hsum_expand
      _ = ∑ i, c1 i • s i := by
        simp [hμsum]
  exact exists_shorter_sum_smul_of_coeff_eq_zero s c1 hs hc1 hsum_c1 i0 hci0

/-- A vector in the pointed cone generated by a set has a nonnegative representation
using at most the dimension of the ambient real module many generators from that set. -/
theorem exists_sum_smul_le_finrank_of_mem_hull [FiniteDimensional ℝ E]
    {S : Set E} {x : E} (hx : x ∈ (PointedCone.hull ℝ S : Set E)) :
    ∃ m : Nat, m ≤ Module.finrank ℝ E ∧
      ∃ (s : Fin m → E) (c : Fin m → ℝ),
        (∀ i, s i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • s i := by
  classical
  let P (m : Nat) := ∃ (s : Fin m → E) (c : Fin m → ℝ),
    (∀ i, s i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • s i
  obtain ⟨m, s, hs, c, hc, heq⟩ := (mem_cone_iff (R := ℝ)).mp hx
  have hP : ∃ m, P m := ⟨m, s, c, hs, hc, heq⟩
  have hmin : P (Nat.find hP) := Nat.find_spec hP
  refine ⟨Nat.find hP, ?_, hmin⟩
  cases hm : Nat.find hP with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨s, c, hs, hc, heq⟩ : P (k + 1) := hm ▸ hmin
    have hnot : ¬ P k := by
      intro hk
      have hle := Nat.find_min' hP hk
      rw [hm] at hle
      exact (Nat.not_succ_le_self k) hle
    have hcpos : ∀ i, 0 < c i := by
      intro i
      by_contra h
      have hzero : c i = 0 := le_antisymm (le_of_not_gt h) (hc i)
      exact hnot (exists_shorter_sum_smul_of_coeff_eq_zero s c hs hc heq i hzero)
    have hind : LinearIndependent ℝ s := by
      by_contra h
      exact hnot (exists_shorter_sum_smul_of_not_linearIndependent s c hs hcpos heq h)
    simpa using hind.fintype_card_le_finrank

end RealCombinations

section Ray

variable {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid E] [Module R E]

/-- The ray generated by a vector is the cone generated by the
singleton containing that vector. -/
abbrev ray (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {E : Type*} [AddCommMonoid E] [Module R E] (r : E) : Set E :=
  cone R ({r} : Set E)

/-- Membership in a ray is membership as a nonnegative scalar multiple of its generator. -/
theorem mem_ray_iff {r x : E} :
    x ∈ ray R r ↔ ∃ a : R, 0 ≤ a ∧ x = a • r := by
  constructor
  · intro hx
    rcases mem_cone_iff.1 hx with ⟨q, v, hv_source, hxcomb⟩
    rcases hxcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
    refine ⟨∑ j, coeff j, Finset.sum_nonneg fun j _ ↦ hcoeff_nonneg j, ?_⟩
    calc
      x = ∑ j, coeff j • v j := hsum
      _ = ∑ j, coeff j • r := by
            congr with j
            rw [Set.mem_singleton_iff.mp (hv_source j)]
      _ = (∑ j, coeff j) • r := by rw [Finset.sum_smul]
  · rintro ⟨a, ha, rfl⟩
    refine mem_cone_iff.2 ⟨1, ![r], ?_, isConicCombination_singleton ha⟩
    intro j
    fin_cases j
    simp

/-- every ray contains the zero vector. -/
theorem ray_zero_mem {r : E} : (0 : E) ∈ ray R r := by
  change (0 : E) ∈ cone R ({r} : Set E)
  exact cone_zero_mem

/-- every generator belongs to its own ray. -/
theorem ray_self_mem (r : E) : r ∈ ray R r := by
  refine mem_ray_iff.2 ⟨1, zero_le_one, ?_⟩
  simp

/-- rays are closed under nonnegative scaling. -/
theorem ray_smul_mem {r x : E} (hx : x ∈ ray R r) {a : R} (ha : 0 ≤ a) :
    a • x ∈ ray R r := by
  change a • x ∈ cone R ({r} : Set E)
  exact cone_smul_mem hx ha

/-- a conic combination of vectors on the same ray still lies
on that ray. -/
theorem ray_conicCombination_mem {q : ℕ} {r : E} {v : Fin q → E} {x : E}
    (hv : ∀ j, v j ∈ ray R r) (hx : IsConicCombination R x v) :
    x ∈ ray R r := by
  change x ∈ cone R ({r} : Set E)
  exact cone_conicCombination_mem hv hx

/-- A ray is the cone generated by the singleton containing its generator. -/
theorem ray_eq_cone_singleton (r : E) :
    ray R r = cone R ({r} : Set E) :=
  rfl

end Ray

section SameRayBridge

variable {R E : Type*}

/-- A witness that one vector is a positive scalar multiple of another. -/
def PositiveScalarMultiple (R : Type*) [Preorder R] [Zero R] {E : Type*} [SMul R E]
    (r r' : E) : Prop :=
  ∃ a : R, 0 < a ∧ r = a • r'

/-- A convenient expansion of `PositiveScalarMultiple`. -/
theorem positiveScalarMultiple_iff [Preorder R] [Zero R] [SMul R E] {r r' : E} :
    PositiveScalarMultiple R r r' ↔ ∃ a : R, 0 < a ∧ r = a • r' :=
  Iff.rfl

/-- Two ray generators are distinct when neither is a positive scalar
multiple of the other. -/
def DistinctRays (R : Type*) [Preorder R] [Zero R] {E : Type*} [SMul R E] (r r' : E) : Prop :=
  ¬ PositiveScalarMultiple R r r' ∧ ¬ PositiveScalarMultiple R r' r

/-- `DistinctRays` matches the source wording in terms of positive scalar multiples. -/
theorem distinctRays_iff_not_positiveScalarMultiple [Preorder R] [Zero R] [SMul R E] {r r' : E} :
    DistinctRays R r r' ↔
      ¬ PositiveScalarMultiple R r r' ∧ ¬ PositiveScalarMultiple R r' r :=
  Iff.rfl

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable [AddCommGroup E] [Module R E]

/-- for nonzero vectors, being a positive scalar multiple is
equivalent to lying on the same mathlib ray. -/
theorem positiveScalarMultiple_iff_sameRay {r r' : E} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    PositiveScalarMultiple R r r' ↔ SameRay R r r' := by
  simp [PositiveScalarMultiple, exists_pos_right_iff_sameRay hr hr']

/-- For nonzero vectors, distinct ray generators are exactly vectors that are not on the same ray in
the sense of mathlib's `SameRay`. -/
theorem distinctRays_iff_not_sameRay {r r' : E} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    DistinctRays R r r' ↔ ¬ SameRay R r r' := by
  simp [DistinctRays, positiveScalarMultiple_iff_sameRay hr hr',
    positiveScalarMultiple_iff_sameRay hr' hr, SameRay.sameRay_comm]

end SameRayBridge


open scoped Pointwise in
/-- The points obtained by adding a nonnegative multiple of `r` to `xbar` form the
singleton translate of the ray generated by `r`. -/
theorem translatedRay_eq_singleton_add_ray
    {E : Type*} [AddCommGroup E] [Module ℝ E] (xbar r : E) :
    {x : E | ∃ μ : ℝ, 0 ≤ μ ∧ x = xbar + μ • r} =
      {xbar} + ray ℝ r := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨μ, hμ, rfl⟩
    refine Set.mem_add.mpr ?_
    refine ⟨xbar, by simp, μ • r, ?_, by simp⟩
    exact Conic.mem_ray_iff.mpr ⟨μ, hμ, rfl⟩
  · intro hx
    rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
    rcases Set.mem_singleton_iff.mp hy with rfl
    rcases Conic.mem_ray_iff.mp hz with ⟨μ, hμ, hμr⟩
    exact ⟨μ, hμ, by simp [hμr]⟩

/-- A zero coefficient in a conic sum can be dropped by restricting to the other indices.
The same embedding preserves both the vector sum and the real linear cost. -/
theorem exists_embedding_drop_zero_coeff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m : Nat} {x : E} (v : Fin (m + 1) → E) (c : Fin (m + 1) → Real)
    (a : Fin (m + 1) → Real)
    (hc : ∀ i, 0 ≤ c i) (hx : x = ∑ i, c i • v i)
    (i0 : Fin (m + 1)) (hci0 : c i0 = 0) :
    ∃ e : Fin m ↪ Fin (m + 1), ∃ c' : Fin m → Real,
      (∀ j, 0 ≤ c' j) ∧
        x = ∑ j, c' j • v (e j) ∧
        (∑ j, c' j * a (e j) = ∑ i, c i * a i) := by
  refine ⟨i0.succAboveEmb, fun j => c (i0.succAboveEmb j),
    fun j => hc (i0.succAboveEmb j), ?_, ?_⟩
  · rw [hx, Fin.sum_univ_succAbove (fun i => c i • v i) i0]
    simp [hci0]
  · rw [Fin.sum_univ_succAbove (fun i => c i * a i) i0]
    simp [hci0]

/-- A conic representation with positive coefficients on linearly dependent generators can
drop a generator without increasing its linear cost if the starting coefficients minimize
that cost among all nonnegative representations on the given generators. -/
lemma exists_shorter_conicCombination_obj_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Nat} {x : E}
    (v : Fin (m + 1) → E) (c : Fin (m + 1) → Real)
    (a : Fin (m + 1) → Real)
    (hcpos : ∀ i, 0 < c i) (hx : x = ∑ i, c i • v i)
    (hlin : ¬ LinearIndependent ℝ v)
    (hmin :
      ∀ c1 : Fin (m + 1) → Real, (∀ i, 0 ≤ c1 i) →
        x = ∑ i, c1 i • v i →
          (∑ i, c i * a i) ≤ ∑ i, c1 i * a i) :
    ∃ e : Fin m ↪ Fin (m + 1), ∃ c' : Fin m → Real,
      (∀ j, 0 ≤ c' j) ∧
        x = ∑ j, c' j • v (e j) ∧
        (∑ j, c' j * a (e j) ≤ ∑ i, c i * a i) := by
  classical
  obtain ⟨μ, hμsum, hμpos⟩ :=
    exists_linear_relation_sum_smul_eq_zero_exists_pos (s := v) hlin
  have hobj : 0 ≤ ∑ i, μ i * a i := by
    have hexists_t : ∃ t > 0, ∀ i, 0 ≤ c i + t * μ i := by
      let Pneg : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => μ i < 0)
      by_cases hPneg : Pneg.Nonempty
      ·
        obtain ⟨i0, hi0P, hmin⟩ :=
          Finset.exists_min_image Pneg (fun i => c i / (- μ i)) hPneg
        have hμneg : μ i0 < 0 := (Finset.mem_filter.mp hi0P).2
        have hpos_ratio : 0 < c i0 / (- μ i0) := by
          have hpos : 0 < - μ i0 := by linarith
          exact div_pos (hcpos i0) hpos
        let t : Real := (c i0 / (- μ i0)) / 2
        have ht_pos : 0 < t := by
          have htwo : (0 : Real) < 2 := by norm_num
          simpa [t] using (div_pos hpos_ratio htwo)
        refine ⟨t, ht_pos, ?_⟩
        intro i
        by_cases hμi : μ i < 0
        ·
          have hi : i ∈ Pneg := by simp [Pneg, hμi]
          have hmin_i : c i0 / (- μ i0) ≤ c i / (- μ i) := hmin i hi
          have ht_le : t ≤ c i / (- μ i) := by
            have ht_le' : t ≤ c i0 / (- μ i0) := by
              have : (c i0 / (- μ i0)) / 2 ≤ c i0 / (- μ i0) := by
                nlinarith [hpos_ratio]
              simpa [t] using this
            exact le_trans ht_le' hmin_i
          have hpos : 0 < - μ i := by linarith
          have hle' : t * (- μ i) ≤ c i := by
            have hle' :=
              (mul_le_mul_of_nonneg_right ht_le (le_of_lt hpos))
            have hne : - μ i ≠ 0 := by linarith
            have hcalc : (c i / (- μ i)) * (- μ i) = c i := by
              have hne' : μ i ≠ 0 := by
                intro hmu
                apply hne
                simp [hmu]
              field_simp [hne, hne']
            simpa [hcalc] using hle'
          have hnonneg : 0 ≤ c i - t * (- μ i) := sub_nonneg.mpr hle'
          simpa [sub_eq_add_neg, mul_neg] using hnonneg
        ·
          have hmu_ge : 0 ≤ μ i := le_of_not_gt hμi
          have hc_ge : 0 ≤ c i := le_of_lt (hcpos i)
          have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
          have hterm : 0 ≤ t * μ i := mul_nonneg ht_nonneg hmu_ge
          exact add_nonneg hc_ge hterm
      ·
        refine ⟨1, by norm_num, ?_⟩
        intro i
        have hmu_ge : 0 ≤ μ i := by
          have hnot : ¬ μ i < 0 := by
            intro hlt
            have : i ∈ Pneg := by simp [Pneg, hlt]
            exact hPneg ⟨i, this⟩
          exact le_of_not_gt hnot
        have hc_ge : 0 ≤ c i := le_of_lt (hcpos i)
        linarith
    rcases hexists_t with ⟨t, ht_pos, hc1⟩
    let c1 : Fin (m + 1) → Real := fun i => c i + t * μ i
    have hc1' : ∀ i, 0 ≤ c1 i := by
      intro i
      simpa [c1] using hc1 i
    have hx1 : x = ∑ i, c1 i • v i := by
      have hsum_expand :
          ∑ i, c1 i • v i =
            ∑ i, c i • v i + t • ∑ i, μ i • v i := by
        calc
          ∑ i, c1 i • v i = ∑ i, (c i + t * μ i) • v i := by rfl
          _ = ∑ i, (c i • v i + (t * μ i) • v i) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                simp [add_smul]
          _ = ∑ i, c i • v i + ∑ i, (t * μ i) • v i := by
                simp [Finset.sum_add_distrib]
          _ = ∑ i, c i • v i + t • ∑ i, μ i • v i := by
                have hmul :
                    ∑ i, (t * μ i) • v i = t • ∑ i, μ i • v i := by
                  calc
                    ∑ i, (t * μ i) • v i = ∑ i, t • (μ i • v i) := by
                      refine Finset.sum_congr rfl ?_
                      intro i _hi
                      simp [mul_smul]
                    _ = t • ∑ i, μ i • v i := by
                      simp [Finset.smul_sum]
                simp [hmul]
      calc
        x = ∑ i, c i • v i := hx
        _ = ∑ i, c1 i • v i := by
              calc
                ∑ i, c i • v i =
                    ∑ i, c i • v i + t • ∑ i, μ i • v i := by
                      simp [hμsum]
                _ = ∑ i, c1 i • v i := by
                      symm
                      exact hsum_expand
    have hmin_le : (∑ i, c i * a i) ≤ ∑ i, c1 i * a i := hmin c1 hc1' hx1
    have hsum_obj :
        ∑ i, c1 i * a i = ∑ i, c i * a i + t * ∑ i, μ i * a i := by
      calc
        ∑ i, c1 i * a i = ∑ i, (c i + t * μ i) * a i := by rfl
        _ = ∑ i, (c i * a i + (t * μ i) * a i) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              ring
        _ = ∑ i, c i * a i + ∑ i, (t * μ i) * a i := by
              simp [Finset.sum_add_distrib]
        _ = ∑ i, c i * a i + t * ∑ i, μ i * a i := by
              have hsum_mul :
                  ∑ i, (t * μ i) * a i = t * ∑ i, μ i * a i := by
                have :
                    ∑ i, t * (μ i * a i) = t * ∑ i, μ i * a i := by
                  simpa using
                    (Finset.mul_sum (s := (Finset.univ : Finset (Fin (m + 1))))
                      (f := fun i => μ i * a i) (a := t)).symm
                simpa [mul_assoc] using this
              simp [hsum_mul]
    have hnonneg : 0 ≤ t * ∑ i, μ i * a i := by
      have : ∑ i, c i * a i ≤ ∑ i, c i * a i + t * ∑ i, μ i * a i := by
        simpa [hsum_obj] using hmin_le
      linarith
    nlinarith [hnonneg, ht_pos]
  let P : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => 0 < μ i)
  have hPne : P.Nonempty := by
    rcases hμpos with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp [P, hi]
  obtain ⟨i0, hi0P, hmin⟩ := Finset.exists_min_image P (fun i => c i / μ i) hPne
  have hμi0 : 0 < μ i0 := (Finset.mem_filter.mp hi0P).2
  have hμi0_ne : μ i0 ≠ 0 := ne_of_gt hμi0
  let lam : Real := c i0 / μ i0
  let c1 : Fin (m + 1) → Real := fun i => c i - lam * μ i
  have hlamnonneg : 0 ≤ lam := by
    exact div_nonneg (le_of_lt (hcpos i0)) (le_of_lt hμi0)
  have hci0 : c1 i0 = 0 := by
    have hmul : (c i0 / μ i0) * μ i0 = c i0 := by
      field_simp [hμi0_ne]
    have hmul' : lam * μ i0 = c i0 := by
      simpa [lam] using hmul
    simp [c1, hmul']
  have hc1 : ∀ i, 0 ≤ c1 i := by
    intro i
    by_cases hμpos_i : 0 < μ i
    · have hi : i ∈ P := by
        simp [P, hμpos_i]
      have hmin_i : lam ≤ c i / μ i := hmin i hi
      have hle : lam * μ i ≤ c i := (le_div_iff₀ hμpos_i).1 hmin_i
      exact sub_nonneg_of_le hle
    · have hμle : μ i ≤ 0 := le_of_not_gt hμpos_i
      have hterm : 0 ≤ -lam * μ i := by
        have : 0 ≤ lam * (-μ i) := mul_nonneg hlamnonneg (neg_nonneg.mpr hμle)
        simpa [mul_comm, mul_left_comm, mul_assoc, mul_neg, neg_mul] using this
      have hc_nonneg : 0 ≤ c i := le_of_lt (hcpos i)
      have : 0 ≤ c i + (-lam * μ i) := add_nonneg hc_nonneg hterm
      simpa [c1, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using this
  have hsum_c1 : x = ∑ i, c1 i • v i := by
    have hsum_expand :
        ∑ i, c i • v i = ∑ i, c1 i • v i + lam • ∑ i, μ i • v i := by
      calc
        ∑ i, c i • v i = ∑ i, (c1 i + lam * μ i) • v i := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [c1, sub_eq_add_neg, add_comm, add_left_comm]
        _ = ∑ i, c1 i • v i + ∑ i, (lam * μ i) • v i := by
          simp [add_smul, Finset.sum_add_distrib]
        _ = ∑ i, c1 i • v i + lam • ∑ i, μ i • v i := by
          have hmul :
              ∑ i, (lam * μ i) • v i = lam • ∑ i, μ i • v i := by
            calc
              ∑ i, (lam * μ i) • v i = ∑ i, lam • (μ i • v i) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                simp [mul_smul]
              _ = lam • ∑ i, μ i • v i := by
                simp [Finset.smul_sum]
          simp [hmul]
    calc
      x = ∑ i, c i • v i := hx
      _ = ∑ i, c1 i • v i + lam • ∑ i, μ i • v i := hsum_expand
      _ = ∑ i, c1 i • v i := by
        simp [hμsum]
  have hobj_le :
      ∑ i, c1 i * a i ≤ ∑ i, c i * a i := by
    have hsum_obj :
        ∑ i, c1 i * a i = ∑ i, c i * a i - lam * ∑ i, μ i * a i := by
      calc
        ∑ i, c1 i * a i = ∑ i, (c i - lam * μ i) * a i := rfl
        _ = ∑ i, (c i * a i - (lam * μ i) * a i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simpa using (sub_mul (c i) (lam * μ i) (a i))
        _ = ∑ i, c i * a i - ∑ i, (lam * μ i) * a i := by
          simp [Finset.sum_sub_distrib]
        _ = ∑ i, c i * a i - lam * ∑ i, μ i * a i := by
          have hsum_mul :
              ∑ i, (lam * μ i) * a i = lam * ∑ i, μ i * a i := by
            have : ∑ i, lam * (μ i * a i) = lam * ∑ i, μ i * a i := by
              simpa using
                (Finset.mul_sum (s := (Finset.univ : Finset (Fin (m + 1))))
                  (f := fun i => μ i * a i) (a := lam)).symm
            simpa [mul_assoc] using this
          simp [hsum_mul]
    have hnonneg : 0 ≤ lam * ∑ i, μ i * a i := by
      exact mul_nonneg hlamnonneg hobj
    have := sub_le_self (∑ i, c i * a i) hnonneg
    simpa [hsum_obj] using this
  rcases
      Conic.exists_embedding_drop_zero_coeff
        v c1 a hc1 hsum_c1 i0 hci0 with
    ⟨e, c', hc', hx', hobj_eq⟩
  have hobj_le' :
      ∑ j, c' j * a (e j) ≤ ∑ i, c i * a i := by
    have hobj_eq' : ∑ j, c' j * a (e j) = ∑ i, c1 i * a i := hobj_eq
    exact hobj_eq'.le.trans hobj_le
  exact ⟨e, c', hc', hx', hobj_le'⟩

end Conic
