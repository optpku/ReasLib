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
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Set
variable {ι E:Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E] {x:E}

-- Finite real coefficients are private proof coordinates for the canonical pointed hull.
private def coeffCone (s:Finset ι) (V:ι→E) : Set E :=
  (fun t:ι→ℝ=>∑i∈s,t i • V i) '' {t | ∀i,0≤t i}

omit [DecidableEq ι] in
private lemma coeffCone_eq_hull (s:Finset ι) (V:ι→E) :
    coeffCone s V = PointedCone.hull ℝ (V '' (s:Set ι)) := by
  ext y
  change y ∈ coeffCone s V ↔ y ∈ Submodule.span {r:ℝ // 0≤r} (V '' (s:Set ι))
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨fun i=>(⟨c i,hc i⟩: {r:ℝ // 0≤r}),rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i=>(c i:ℝ),fun i=>(c i).property,rfl⟩

private lemma mem_coeffCone_erase (s : Finset ι) (V : ι → E)
    (nidp : ¬LinearIndependent ℝ (fun i:s=>V i)) (xincV : x ∈ coeffCone s V) :
    ∃ y : s, x ∈ coeffCone (s.erase y) V := by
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
    have nidp' : ¬LinearIndependent ℝ (fun i:s=>V₀ i) := by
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
    have pos_case (k : s → ℝ) (ksum0 : (Finset.sum univ fun i ↦ k i • (fun i:s=>V₀ i) i) = 0)
        (j : s) (kjpos : 0 < k j) : ∃ y : s, x ∈ coeffCone (s.erase y) V := by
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
    (hdep : ¬ LinearIndependent ℝ (fun i : s ↦ V i.1))
    (hx : x ∈ (PointedCone.hull ℝ (V '' (s : Set ι)) : Set E)) :
    ∃ j ∈ s, x ∈ (PointedCone.hull ℝ (V '' (s.erase j : Set ι)) : Set E) := by
  have hcoeff : x ∈ coeffCone s V := by rwa [coeffCone_eq_hull]
  obtain ⟨j, hj⟩ := mem_coeffCone_erase s V hdep hcoeff
  rw [coeffCone_eq_hull] at hj
  exact ⟨j.1, j.2, hj⟩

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

omit [DecidableEq ι] in
/-- A point in a finitely generated pointed cone has a linearly independent generating
subfamily of least cardinality among all subfamilies of the given generators.
The index type may have repeated or zero generators; the ambient space is purely algebraic. -/
theorem PointedCone.exists_minimal_linearIndependent (s:Finset ι) (V:ι→E)
    (hx:x∈PointedCone.hull ℝ (V '' (s:Set ι))) :
    ∃τ:Finset ι,τ⊆s ∧ x∈PointedCone.hull ℝ (V '' (τ:Set ι)) ∧
      LinearIndependent ℝ (fun i:τ=>V i) ∧
      ∀σ:Finset ι,σ⊆s→x∈PointedCone.hull ℝ (V '' (σ:Set ι))→τ.card≤σ.card := by
  classical
  have xin : x∈coeffCone s V := by rwa [coeffCone_eq_hull]
  let idx := {τ:Finset ι | τ⊆s ∧ x∈coeffCone τ V}
  have hfin : idx.Finite := by
    apply (Finset.finite_toSet s.powerset).subset
    intro τ hτ
    exact Finset.mem_powerset.mpr hτ.1
  have hne : idx.Nonempty := ⟨s,Finset.Subset.refl s,xin⟩
  obtain ⟨τ,hτ,hcard⟩ := idx.exists_min_image Finset.card hfin hne
  have hminimal : ∀σ:Finset ι,σ⊆s→x∈coeffCone σ V→τ.card≤σ.card :=
    fun σ hs hx=>hcard σ ⟨hs,hx⟩
  have hind : LinearIndependent ℝ (fun i:τ=>V i) := by
    by_contra hnot
    obtain ⟨y,hy⟩ := mem_coeffCone_erase τ V hnot hτ.2
    have hc := hminimal (τ.erase y) (Finset.Subset.trans (Finset.erase_subset (y:ι) τ) hτ.1) hy
    exact (not_lt_of_ge hc) (Finset.card_erase_lt_of_mem y.property)
  refine ⟨τ,hτ.1,?_,hind,?_⟩
  · change x ∈ (PointedCone.hull ℝ (V '' (τ:Set ι)):Set E)
    rw [←coeffCone_eq_hull]
    exact hτ.2
  · intro σ hs hx
    apply hminimal σ hs
    rwa [coeffCone_eq_hull]
