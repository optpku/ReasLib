/-
Source: https://github.com/optsuite/optlib
See LICENSES/Optlib.NOTICE.
-/

/-
Copyright (c) 2024 Shengyang Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengyang Xu, Chenyi Li
Adapted from Optlib to canonical pointed cones and general real modules.
-/
module
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.Geometry.Convex.Cone.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Geometry.Convex.Conic
import ReasLib.LinearAlgebra.LinearIndependent

/-!
# Conic Carathéodory theorem

A point in the pointed cone hull of a linearly dependent finite family remains in the
hull after some generator is removed. Consequently a subfamily of least cardinality
whose hull contains the point is linearly independent.

In finite dimension, every point in the pointed cone hull of a set is a nonnegative
combination of linearly independent generators, with at most as many terms as the
dimension of the set's linear span. For a union of convex sets in `ℝⁿ`, a nonzero
point admits such a representation using at most one generator from each labeled set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/


@[expose] public section
noncomputable section
open Finset Set

section OrderedField

variable {ι 𝕜 E : Type*} [DecidableEq ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {x : E}

-- Finite nonnegative coefficients are private proof coordinates for the canonical pointed hull.
variable (𝕜) in
private def coeffCone (s:Finset ι) (V:ι→E) : Set E :=
  (fun t:ι→𝕜=>∑i∈s,t i • V i) '' {t | ∀i,0≤t i}

omit [DecidableEq ι] in
private lemma coeffCone_eq_hull (s:Finset ι) (V:ι→E) :
    coeffCone 𝕜 s V = PointedCone.hull 𝕜 (V '' (s:Set ι)) := by
  ext y
  change y ∈ coeffCone 𝕜 s V ↔ y ∈ Submodule.span {r:𝕜 // 0≤r} (V '' (s:Set ι))
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨fun i=>(⟨c i,hc i⟩: {r:𝕜 // 0≤r}),rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i=>(c i:𝕜),fun i=>(c i).property,rfl⟩

private lemma mem_coeffCone_erase (s : Finset ι) (V : ι → E)
    (nidp : ¬LinearIndependent 𝕜 (fun i:s=>V i)) (xincV : x ∈ coeffCone 𝕜 s V) :
    ∃ y : s, x ∈ coeffCone 𝕜 (s.erase y) V := by
  simp [coeffCone] at xincV
  rcases xincV with ⟨t, tin, xdecompose⟩
  by_cases ht : ∃ i₀ : s, t i₀ = 0
  · rcases ht with ⟨i₀, hti₀⟩
    use i₀; simp [coeffCone]; use t
    constructor
    · simp [tin]
    · rw [← xdecompose, hti₀]; simp
  · have tpos : ∀ i : s, 0 < t i := by
      intro i; simp at ht; exact Ne.lt_of_le' (ht i i.prop) (tin i)
    let V₀ := fun i : ι ↦ t i • V i
    have nidp' : ¬LinearIndependent 𝕜 (fun i:s=>V₀ i) := by
      obtain ⟨τ, k, ksum0, kextn0⟩ := not_linearIndependent_iff.1 nidp
      let k' := fun i : s ↦ k i / t i
      rw [not_linearIndependent_iff]
      use τ; use k'; constructor
      · rw [← ksum0]; simp [k', V₀]
        apply Finset.sum_congr; simp
        intro i _; rw [smul_smul, div_mul_cancel₀]; linarith [tpos i]
      · obtain ⟨i₀, i₀in, ki₀ne0⟩ := kextn0
        use i₀ ; use i₀in
        simp [k']; push Not; use ki₀ne0; linarith [tpos i₀]
    have pos_case (k : s → 𝕜) (ksum0 : (Finset.sum univ fun i ↦ k i • (fun i:s=>V₀ i) i) = 0)
        (j : s) (kjpos : 0 < k j) : ∃ y : s, x ∈ coeffCone 𝕜 (s.erase y) V := by
      have maxk : ∃ j₀ : s, ∀ j : s, k j ≤ k j₀ := by
        let k' := fun i : ι ↦ if hi : i ∈ s then k ⟨i, hi⟩ else 0
        have sne : s.Nonempty := by use j; simp
        apply (s.exists_max_image k') at sne
        obtain ⟨j₀, j₀in, hj₀⟩ := sne; use ⟨j₀, j₀in⟩
        intro j; specialize hj₀ j j.prop; simp [k', j₀in] at hj₀; apply hj₀
      rcases maxk with ⟨j₀, kj₀max⟩
      have kj₀pos : 0 < k j₀ := by linarith [kj₀max j]
      let β := fun i : ι => if hi : i ∈ s then (t i * k ⟨i, hi⟩) else 0
      let α := fun i : ι => t i - β i / k j₀
      have αpos : ∀ i : s, 0 ≤ α i := by
        intro i; simp [α, β]; rw [mul_div_assoc]
        apply mul_le_of_le_one_right; linarith [tpos i]
        rw [div_le_one]; linarith [kj₀max i]; linarith
      use j₀; simp [coeffCone]; use α
      constructor
      · intro i
        by_cases hi : i ∈ s
        · linarith [αpos ⟨i, hi⟩]
        · simp [α, hi, β]; linarith [tin i]
      · have hαj₀ : α j₀ = 0 := by simp [α,β,ne_of_gt kj₀pos]
        rw [hαj₀, ← xdecompose]; simp [α]
        have aux : (Finset.sum s fun x ↦ (t x - β x / k j₀) • V x) =
            (Finset.sum s fun x ↦ t x • V x) - (1 / k j₀) • (Finset.sum s fun x ↦ β x • V x) := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [smul_smul,sub_smul]
          congr 2; ring
        rw [aux]; simp; right
        simp [V₀] at ksum0; rw [← ksum0, ← Finset.sum_attach]
        apply Finset.sum_congr rfl
        intro i hi
        simp [β, smul_smul,mul_comm]
    obtain ⟨k, ksum0, kextn0⟩ := Fintype.not_linearIndependent_iff.1 nidp'
    rcases kextn0 with ⟨j, kjneq0⟩
    by_cases kjpos: 0 < k j
    · apply pos_case k ksum0 j kjpos
    · let k' := fun i : s => - k i
      have k'sum0 : (Finset.sum univ fun i ↦ k' i • (fun i:s=>V₀ i) i) = 0 := by
        simp at ksum0; simp [k', ksum0]
      have k'jpos : 0 < k' j := by simp [k']; simp at kjpos; exact Ne.lt_of_le kjneq0 kjpos
      apply pos_case k' k'sum0 j k'jpos

/-- Each point in the pointed cone hull of a finite linearly dependent family
belongs to the hull of the family with some generator erased. -/
theorem PointedCone.exists_mem_hull_finset_erase_of_not_linearIndependent
    {s : Finset ι} {V : ι → E}
    (hdep : ¬ LinearIndependent 𝕜 (fun i : s ↦ V i.1))
    (hx : x ∈ (PointedCone.hull 𝕜 (V '' (s : Set ι)) : Set E)) :
    ∃ j ∈ s, x ∈ (PointedCone.hull 𝕜 (V '' (s.erase j : Set ι)) : Set E) := by
  have hcoeff : x ∈ coeffCone 𝕜 s V := by rwa [coeffCone_eq_hull]
  obtain ⟨j, hj⟩ := mem_coeffCone_erase s V hdep hcoeff
  rw [coeffCone_eq_hull] at hj
  exact ⟨j.1, j.2, hj⟩

omit [DecidableEq ι] in
/-- A point in a finitely generated pointed cone has a linearly independent generating
subfamily of least cardinality among all subfamilies of the given generators.
The index type may have repeated or zero generators; the ambient space is purely algebraic. -/
theorem PointedCone.exists_minimal_linearIndependent (s:Finset ι) (V:ι→E)
    (hx:x∈PointedCone.hull 𝕜 (V '' (s:Set ι))) :
    ∃τ:Finset ι,τ⊆s ∧ x∈PointedCone.hull 𝕜 (V '' (τ:Set ι)) ∧
      LinearIndependent 𝕜 (fun i:τ=>V i) ∧
      ∀σ:Finset ι,σ⊆s→x∈PointedCone.hull 𝕜 (V '' (σ:Set ι))→τ.card≤σ.card := by
  classical
  have xin : x∈coeffCone 𝕜 s V := by rwa [coeffCone_eq_hull]
  let idx := {τ:Finset ι | τ⊆s ∧ x∈coeffCone 𝕜 τ V}
  have hfin : idx.Finite := by
    apply (Finset.finite_toSet s.powerset).subset
    intro τ hτ
    exact Finset.mem_powerset.mpr hτ.1
  have hne : idx.Nonempty := ⟨s,Finset.Subset.refl s,xin⟩
  obtain ⟨τ,hτ,hcard⟩ := idx.exists_min_image Finset.card hfin hne
  have hminimal : ∀σ:Finset ι,σ⊆s→x∈coeffCone 𝕜 σ V→τ.card≤σ.card :=
    fun σ hs hx=>hcard σ ⟨hs,hx⟩
  have hind : LinearIndependent 𝕜 (fun i:τ=>V i) := by
    by_contra hnot
    obtain ⟨y,hy⟩ := mem_coeffCone_erase τ V hnot hτ.2
    have hc := hminimal (τ.erase y) (Finset.Subset.trans (Finset.erase_subset (y:ι) τ) hτ.1) hy
    exact (not_lt_of_ge hc) (Finset.card_erase_lt_of_mem y.property)
  refine ⟨τ,hτ.1,?_,hind,?_⟩
  · change x ∈ (PointedCone.hull 𝕜 (V '' (τ:Set ι)):Set E)
    rw [←coeffCone_eq_hull]
    exact hτ.2
  · intro σ hs hx
    apply hminimal σ hs
    rwa [coeffCone_eq_hull]

end OrderedField

section Real

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- The pointed cone hull of a finite linearly dependent family is the union of
the pointed hulls obtained by erasing one generator at a time. -/
theorem PointedCone.hull_finset_image_eq_biUnion_erase_of_not_linearIndependent
    (s : Finset ι) (V : ι → E)
    (hdep : ¬ LinearIndependent ℝ (fun i : s ↦ V i.1)) :
    (PointedCone.hull ℝ (V '' (s : Set ι)) : Set E) =
      ⋃ j ∈ s, (PointedCone.hull ℝ (V '' (s.erase j : Set ι)) : Set E) := by
  ext y
  constructor
  · intro hy
    obtain ⟨j, hj, hyj⟩ := PointedCone.exists_mem_hull_finset_erase_of_not_linearIndependent hdep hy
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hyj⟩⟩
  · intro hy
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨_, hyj⟩ := Set.mem_iUnion.mp hyj
    have hsubset : (s.erase j : Set ι) ⊆ (s : Set ι) := Finset.erase_subset j s
    exact Submodule.span_mono (Set.image_mono hsubset) hyj

end Real

namespace PointedCone

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- A point in the pointed cone hull of a linearly dependent finset remains in the hull
after erasing some member of the finset. -/
theorem exists_mem_hull_erase_of_not_linearIndependent [DecidableEq E] {t : Finset E}
    (ht : ¬ LinearIndependent 𝕜 (fun x : t => (x : E))) {x : E}
    (hx : x ∈ PointedCone.hull 𝕜 (↑t : Set E)) :
    ∃ y : t, x ∈ PointedCone.hull 𝕜 (↑(t.erase y) : Set E) := by
  have hx' : x ∈ PointedCone.hull 𝕜 (id '' (t : Set E)) := by
    simpa only [Set.image_id] using hx
  obtain ⟨y, hy, hmem⟩ := exists_mem_hull_finset_erase_of_not_linearIndependent
    (V := id) ht hx'
  change x ∈ PointedCone.hull 𝕜 (id '' (t.erase y : Set E)) at hmem
  exact ⟨⟨y, hy⟩, by simpa only [Set.image_id] using hmem⟩

/-- A point in the pointed cone hull of a finset lies in the hull of a linearly
independent subfinset. -/
theorem exists_linearIndependent_finset_subset [DecidableEq E] {t : Finset E} {x : E}
    (hx : x ∈ PointedCone.hull 𝕜 (↑t : Set E)) :
    ∃ u : Finset E, u ⊆ t ∧ LinearIndependent 𝕜 (fun i : u => (i : E)) ∧
      x ∈ PointedCone.hull 𝕜 (↑u : Set E) := by
  have hx' : x ∈ PointedCone.hull 𝕜 (id '' (t : Set E)) := by
    simpa only [Set.image_id] using hx
  obtain ⟨u, hu, hmem, hind, _⟩ := exists_minimal_linearIndependent t id hx'
  exact ⟨u, hu, hind, by simpa only [Set.image_id] using hmem⟩

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

/-- Conic Carathéodory theorem. In a finite-dimensional module over an ordered field,
every point in the pointed cone hull of `X` is a nonnegative linear combination of
a linearly independent family in `X` of size at most the dimension of the span of `X`. -/
theorem exists_linearIndependent_conicCombination
    {X : Set E} {v : E} (hv : v ∈ PointedCone.hull 𝕜 X) :
    ∃ q : ℕ, ∃ r : Fin q → E, (∀ j, r j ∈ X) ∧ LinearIndependent 𝕜 r ∧
      q ≤ Module.finrank 𝕜 (Submodule.span 𝕜 X) ∧
      ∃ coeff : Fin q → 𝕜, (∀ j, 0 ≤ coeff j) ∧ v = ∑ j, coeff j • r j := by
  classical
  rw [PointedCone.mem_hull_set] at hv
  obtain ⟨c, hcX, hcoeff, hsum⟩ := hv
  let s : Finset E := c.support.erase 0
  have hv_s : v ∈ PointedCone.hull 𝕜 (↑s : Set E) := by
    -- Restrict the original cone witness to its nonzero generators.
    refine mem_hull_finset_of_nonneg_sum (t := s) (coeff := fun i ↦ c i) ?_ ?_
    · intro i
      exact hcoeff i
    · calc
        v = Finset.sum c.support (fun y ↦ c y • y) := by simpa [Finsupp.sum] using hsum.symm
        _ = Finset.sum s (fun y ↦ c y • y) := by
          by_cases h0 : (0 : E) ∈ c.support
          · rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 c.support)]
            simp [s]
          · simp [s, Finset.erase_eq_of_notMem h0]
        _ = ∑ i : s, c i • (i : E) := by
          simpa using (Finset.sum_coe_sort s (fun y ↦ c y • y)).symm
  obtain ⟨u, hu_subset, hu_ind, hv_u⟩ :=
    exists_linearIndependent_finset_subset (t := s) hv_s
  obtain ⟨coeffU, hcoeffU, hv_sum⟩ :=
    exists_nonneg_sum_of_mem_hull_finset (t := u) hv_u
  let e : u ≃ Fin u.card := Finset.equivFin u
  let r : Fin u.card → E := fun j ↦ (e.symm j : E)
  let coeff : Fin u.card → 𝕜 := fun j ↦ coeffU (e.symm j)
  have hr_mem : ∀ j, r j ∈ X := by
    intro j
    have hs_mem : (e.symm j : E) ∈ s := hu_subset (e.symm j).property
    exact hcX (Finset.mem_of_mem_erase hs_mem)
  have hr_ind : LinearIndependent 𝕜 r := by
    -- Transport linear independence from the subtype support to the canonical `Fin` indexing.
    exact hu_ind.comp e.symm e.symm.injective
  have hrange_subset : Set.range r ⊆ X := by
    rintro _ ⟨j, rfl⟩
    exact hr_mem j
  have hcard : u.card ≤ Module.finrank 𝕜 (Submodule.span 𝕜 X) := by
    calc
      u.card = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range r)) := by
        simpa [r] using (finrank_span_eq_card hr_ind).symm
      _ ≤ Module.finrank 𝕜 (Submodule.span 𝕜 X) := by
        exact Submodule.finrank_mono (Submodule.span_mono hrange_subset)
  have hv_fin :
      v = ∑ j : Fin u.card, coeff j • r j := by
    -- Reindex the subtype-indexed conic combination onto `Fin u.card`.
    calc
      v = ∑ i : u, coeffU i • (i : E) := hv_sum
      _ = ∑ j : Fin u.card, coeffU (e.symm j) • ((e.symm j : u) : E) := by
        exact
          (Fintype.sum_equiv e.symm _ (fun i : u ↦ coeffU i • (i : E))
            (fun j ↦ rfl)).symm
  refine ⟨u.card, r, hr_mem, hr_ind, hcard, coeff, ?_, hv_fin⟩
  intro j
  exact hcoeffU (e.symm j)

end FiniteDimensional

end PointedCone

namespace PointedCone

/-- A nonnegative weighted sum with a zero coefficient has a representation with one fewer
term and an embedding of the shortened index type into the original index type. -/
lemma exists_embedding_sum_smul_of_coeff_eq_zero {m : Nat}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {y : V}
    (s : Fin (m + 1) → V) (c : Fin (m + 1) → Real)
    (hc : ∀ i, 0 ≤ c i) (hsum : y = ∑ i, c i • s i)
    (i0 : Fin (m + 1)) (hci0 : c i0 = 0) :
    ∃ e : Fin m ↪ Fin (m + 1), ∃ c' : Fin m → Real,
      (∀ j, 0 ≤ c' j) ∧ y = ∑ j, c' j • s (e j) := by
  refine ⟨i0.succAboveEmb, fun j => c (i0.succAbove j), fun j => hc _, ?_⟩
  rw [hsum, Fin.sum_univ_succAbove (fun i => c i • s i) i0]
  simp [hci0]

/-- A strictly positive weighted sum of a linearly dependent family has a nonnegative
representation on a subfamily with one fewer index, selected by an embedding. -/
lemma exists_embedding_sum_smul_of_not_linearIndependent {m : Nat}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {y : V}
    (s : Fin (m + 1) → V) (c : Fin (m + 1) → Real)
    (hc : ∀ i, 0 < c i) (hsum : y = ∑ i, c i • s i)
    (hlin : ¬ LinearIndependent ℝ s) :
    ∃ e : Fin m ↪ Fin (m + 1), ∃ c' : Fin m → Real,
      (∀ j, 0 ≤ c' j) ∧ y = ∑ j, c' j • s (e j) := by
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
  exact exists_embedding_sum_smul_of_coeff_eq_zero s c1 hc1 hsum_c1 i0 hci0

end PointedCone

/-- A nonzero vector written as a nonnegative sum of finitely many Euclidean vectors
has a nonnegative representation on a linearly independent subfamily of no greater size. -/
lemma exists_linearIndependent_nonnegLinearCombination_subfamily {n k : Nat}
    {x : Fin n → Real} (v : Fin k → Fin n → Real) (c : Fin k → Real)
    (hc : ∀ j, 0 ≤ c j) (hx : x = ∑ j, c j • v j) (hx_ne : x ≠ 0) :
    ∃ m : Nat, m ≤ k ∧
      ∃ (e : Fin m ↪ Fin k) (c' : Fin m → Real),
        (∀ j, 0 ≤ c' j) ∧
          LinearIndependent ℝ (fun j => v (e j)) ∧
            x = ∑ j, c' j • v (e j) := by
  classical
  induction k with
  | zero =>
      exfalso
      have : x = 0 := by
        simpa using hx
      exact hx_ne this
  | succ k ih =>
      by_cases hzero : ∃ i : Fin (k + 1), c i = 0
      · rcases hzero with ⟨i0, hi0⟩
        rcases
            PointedCone.exists_embedding_sum_smul_of_coeff_eq_zero v c hc hx i0 hi0 with
          ⟨e0, c0, hc0, hx0⟩
        rcases
            ih (v := fun j => v (e0 j)) (c := c0) (hc := hc0) (hx := hx0) with
          ⟨m, hm_le, e1, c1, hc1, hlin, hsum⟩
        let e : Fin m ↪ Fin (k + 1) :=
          { toFun := fun j => e0 (e1 j)
            inj' := by
              intro j1 j2 h
              exact e1.injective (e0.injective h) }
        refine ⟨m, ?_, e, c1, hc1, ?_, ?_⟩
        · exact le_trans hm_le (Nat.le_succ k)
        · exact hlin
        · exact hsum
      · have hpos : ∀ i, 0 < c i := by
          intro i
          have hne : c i ≠ 0 := by
            intro hci
            exact hzero ⟨i, hci⟩
          exact lt_of_le_of_ne (hc i) (by simpa [eq_comm] using hne)
        by_cases hlin : LinearIndependent ℝ v
        · refine ⟨k + 1, le_rfl, Function.Embedding.refl _, c, hc, ?_, ?_⟩
          · simpa using hlin
          · simpa using hx
        · rcases
            PointedCone.exists_embedding_sum_smul_of_not_linearIndependent v c hpos hx hlin with
            ⟨e0, c0, hc0, hx0⟩
          rcases
              ih (v := fun j => v (e0 j)) (c := c0) (hc := hc0) (hx := hx0) with
            ⟨m, hm_le, e1, c1, hc1, hlin', hsum⟩
          let e : Fin m ↪ Fin (k + 1) :=
            { toFun := fun j => e0 (e1 j)
              inj' := by
                intro j1 j2 h
                exact e1.injective (e0.injective h) }
          refine ⟨m, ?_, e, c1, hc1, ?_, ?_⟩
          · exact le_trans hm_le (Nat.le_succ k)
          · exact hlin'
          · exact hsum

namespace PointedCone

/-- A nonzero vector in the pointed cone generated by a union of nonempty convex sets in
`ℝⁿ` is a nonnegative combination of at most `n` linearly independent generators, each
from a different labeled set. -/
theorem exists_linearIndependent_combination_of_mem_iUnion
    {n : Nat} {I : Type*} (Cᵢ : I → Set (Fin n → Real)) (_hnonempty : ∀ i, (Cᵢ i).Nonempty)
    (hconv : ∀ i, Convex ℝ (Cᵢ i)) {x : Fin n → Real} :
    x ∈ (PointedCone.hull ℝ (⋃ i, Cᵢ i) : Set (Fin n → ℝ)) →
      x ≠ 0 →
        ∃ m : Nat, m ≤ n ∧
          ∃ (idx : Fin m → I) (v : Fin m → Fin n → Real) (c : Fin m → Real),
            Function.Injective idx ∧ (∀ j, v j ∈ Cᵢ (idx j)) ∧
              LinearIndependent ℝ v ∧ (∀ j, 0 ≤ c j) ∧ x = ∑ j, c j • v j := by
  classical
  intro hx hx_ne
  obtain ⟨k, hk, v, c, hv, hc, hx_sum⟩ :=
    Conic.exists_sum_smul_le_finrank_of_mem_hull hx
  have hk_le : k ≤ n := by simpa [Module.finrank_fin_fun] using hk
  have hmem : ∀ j, ∃ i, v j ∈ Cᵢ i := by
    intro j
    rcases Set.mem_iUnion.mp (hv j) with ⟨i, hi⟩
    exact ⟨i, hi⟩
  rcases
      ReasLib.Analysis.Convex.exists_injective_nonneg_sum_smul Cᵢ hconv v c hc hx_sum hmem with
    ⟨m, hm_le, idx, v', c', hidx, hv', hc', hx'⟩
  rcases
      exists_linearIndependent_nonnegLinearCombination_subfamily
        (n := n) (k := m) (v := v') (c := c') (hc := hc') (hx := hx')
        (hx_ne := hx_ne) with
    ⟨m', hm'_le, e, c'', hc'', hlin, hx''⟩
  let idx' : Fin m' → I := fun j => idx (e j)
  have hidx' : Function.Injective idx' := by
    intro j1 j2 h
    apply e.injective
    apply hidx
    simpa [idx'] using h
  have hv'' : ∀ j, v' (e j) ∈ Cᵢ (idx' j) := by
    intro j
    simpa [idx'] using hv' (e j)
  have hm'_le_n : m' ≤ n := le_trans hm'_le (le_trans hm_le hk_le)
  refine ⟨m', hm'_le_n, idx', (fun j => v' (e j)), c'', hidx', hv'', hlin, hc'', ?_⟩
  simpa using hx''

end PointedCone
