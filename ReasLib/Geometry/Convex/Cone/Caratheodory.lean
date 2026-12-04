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
