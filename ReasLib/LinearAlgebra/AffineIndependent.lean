/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Basic.Real.Basic

/-!
# Affine independence and homogeneous coordinates

A finite family indexed by `Fin (q + 1)` is affinely independent exactly
when the differences from its zeroth point are linearly independent. For
vectors, this is also equivalent to linear independence of their homogeneous
lifts `(x, 1)`. Another criterion says each point lies outside the affine
span of all the others.

Over the reals, a nonempty affinely independent family gives an affine basis
of its span. In a finite-dimensional real affine space, a point of a set
can be chosen as the first vertex of an affinely independent family in the
set with size one more than the dimension of its affine span.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/


open scoped Affine BigOperators

@[expose] public section

/-- The homogeneous lift `(x, 1)` of a vector `x`, viewed in `V × k`. -/
def homogeneousLift (k : Type*) [One k] {V : Type*} (x : V) : V × k :=
  (x, 1)

/-- The first projection of a homogeneous lift recovers the original vector. -/
@[simp] theorem homogeneousLift_fst {k : Type*} [One k] {V : Type*} (x : V) :
    (homogeneousLift k x).1 = x :=
  rfl

/-- The second projection of a homogeneous lift is the multiplicative unit. -/
@[simp] theorem homogeneousLift_snd {k : Type*} [One k] {V : Type*} (x : V) :
    (homogeneousLift k x).2 = 1 :=
  rfl

section Affine

variable {k : Type*} {V : Type*} {P : Type*} [Ring k] [AddCommGroup V] [Module k V]
variable [AffineSpace V P]
variable (k)

/-- Reindexing `affineIndependent_iff_linearIndependent_vsub` along `Fin.succ` identifies affine
independence of a `Fin (q + 1)`-family with linear independence of the tail vectors based at the
zeroth point. -/
theorem affineIndependent_iff_linearIndependent_tail_vsub {q : ℕ} (p : Fin (q + 1) → P) :
    AffineIndependent k p ↔
      LinearIndependent k (fun i : Fin q ↦ p i.succ -ᵥ p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub k p 0]
  have hcomp :
      (fun i : {j : Fin (q + 1) // j ≠ 0} ↦ (p i -ᵥ p 0 : V)) ∘
          finSuccAboveEquiv (0 : Fin (q + 1)) =
        (fun i : Fin q ↦ p i.succ -ᵥ p 0) := by
    funext i
    simp [finSuccAboveEquiv_apply]
  exact (linearIndependent_equiv'
    (finSuccAboveEquiv (0 : Fin (q + 1))) hcomp).symm

variable {k}

end Affine

section RingModule

variable {k : Type*} {V : Type*}
variable [Ring k] [AddCommGroup V] [Module k V]

private lemma homogeneousLift_combination_eq_zero_iff {q : ℕ}
    (x : Fin (q + 1) → V) {s : Finset (Fin q)} {g : Fin q → k} :
    (-∑ i ∈ s, g i) • homogeneousLift k (x 0) +
        ∑ i ∈ s, g i • homogeneousLift k (x i.succ) = 0 ↔
      ∑ i ∈ s, g i • (x i.succ - x 0) = 0 := by
  constructor
  · intro h
    have hfst :
        (-∑ i ∈ s, g i) • x 0 + ∑ i ∈ s, g i • x i.succ = 0 := by
      simpa [homogeneousLift, Prod.fst_sum] using congrArg Prod.fst h
    calc
      ∑ i ∈ s, g i • (x i.succ - x 0)
          = ∑ i ∈ s, g i • x i.succ - (∑ i ∈ s, g i) • x 0 := by
              simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = 0 := by
            simpa [sub_eq_add_neg, add_comm, neg_smul] using hfst
  · intro h
    apply Prod.ext
    · calc
        ((-∑ i ∈ s, g i) • homogeneousLift k (x 0) +
            ∑ i ∈ s, g i • homogeneousLift k (x i.succ)).1
            = (-∑ i ∈ s, g i) • x 0 + ∑ i ∈ s, g i • x i.succ := by
                simp [homogeneousLift, Prod.fst_sum]
        (-∑ i ∈ s, g i) • x 0 + ∑ i ∈ s, g i • x i.succ
            = ∑ i ∈ s, g i • x i.succ - (∑ i ∈ s, g i) • x 0 := by
                simp [sub_eq_add_neg, add_comm, neg_smul]
        _ = ∑ i ∈ s, g i • (x i.succ - x 0) := by
              simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        _ = 0 := h
    · simp [homogeneousLift, Prod.snd_sum]

/-- For points `x 0, x 1, ..., x q` in a `k`-module, affine independence is
equivalent to linear independence of the difference vectors `x 1 - x 0, ..., x q - x 0`. -/
theorem affineIndependent_iff_linearIndependent_tail_sub {q : ℕ}
    (x : Fin (q + 1) → V) :
    AffineIndependent k x ↔
      LinearIndependent k (fun i : Fin q ↦ x i.succ - x 0) := by
  simpa [vsub_eq_sub] using affineIndependent_iff_linearIndependent_tail_vsub k x

end RingModule

section DivisionRingModule

variable {k : Type*} {V : Type*}
variable [DivisionRing k] [AddCommGroup V] [Module k V]

/-- The difference vectors `x 1 - x 0, ..., x q - x 0` are linearly independent
if and only if the lifted vectors `(x 0, 1), ..., (x q, 1)` in `V × k` are linearly independent. -/
theorem linearIndependent_tail_sub_iff_linearIndependent_homogeneous_lift {q : ℕ}
    (x : Fin (q + 1) → V) :
    LinearIndependent k (fun i : Fin q ↦ x i.succ - x 0) ↔
      LinearIndependent k (homogeneousLift k ∘ x) := by
  constructor
  · intro hdiff
    rw [linearIndependent_finSucc]
    change
      LinearIndependent k (fun i : Fin q ↦ homogeneousLift k (x i.succ)) ∧
        homogeneousLift k (x 0) ∉
          Submodule.span k (Set.range (fun i : Fin q ↦ homogeneousLift k (x i.succ)))
    constructor
    · rw [linearIndependent_iff']
      intro s g hg i hi
      have hsum : ∑ j ∈ s, g j = 0 := by
        simpa [homogeneousLift, Prod.snd_sum] using congrArg Prod.snd hg
      have hvec : ∑ j ∈ s, g j • x j.succ = 0 := by
        simpa [homogeneousLift, Prod.fst_sum] using congrArg Prod.fst hg
      have hdiff' : ∑ j ∈ s, g j • (x j.succ - x 0) = 0 := by
        calc
          ∑ j ∈ s, g j • (x j.succ - x 0)
              = ∑ j ∈ s, g j • x j.succ - ∑ j ∈ s, g j • x 0 := by
                  simp [smul_sub, Finset.sum_sub_distrib]
          _ = ∑ j ∈ s, g j • x j.succ - (∑ j ∈ s, g j) • x 0 := by
                rw [Finset.sum_smul]
          _ = 0 := by simp [hsum, hvec]
      exact (linearIndependent_iff'.1 hdiff) s g hdiff' i hi
    · intro hx
      rcases (Submodule.mem_span_range_iff_exists_fun k).1 hx with ⟨c, hc⟩
      have hsum : ∑ i, c i = 1 := by
        simpa [homogeneousLift, Prod.snd_sum] using congrArg Prod.snd hc
      have hvec : ∑ i, c i • x i.succ = x 0 := by
        simpa [homogeneousLift, Prod.fst_sum] using congrArg Prod.fst hc
      have hcomb : ∑ i, c i • (x i.succ - x 0) = 0 := by
        calc
          ∑ i, c i • (x i.succ - x 0)
              = ∑ i, c i • x i.succ - ∑ i, c i • x 0 := by
                  simp [smul_sub, Finset.sum_sub_distrib]
          _ = ∑ i, c i • x i.succ - (∑ i, c i) • x 0 := by
                rw [Finset.sum_smul]
          _ = x 0 - 1 • x 0 := by simp [hvec, hsum]
          _ = 0 := by simp
      have hc_zero := (linearIndependent_iff'.1 hdiff) Finset.univ c hcomb
      have hsum_zero : ∑ i, c i = 0 := by
        simp [hc_zero]
      have h10 : (1 : k) = 0 := by rw [← hsum, hsum_zero]
      exact one_ne_zero h10
  · intro hlift
    rw [linearIndependent_iff']
    intro s g hg i hi
    let gLift : Fin (q + 1) → k := Fin.cases (-∑ j ∈ s, g j) g
    have hzero :
        ∑ j ∈ insert 0 (s.map (Fin.succEmb q)), gLift j • homogeneousLift k (x j) = 0 := by
      have hs0 : (0 : Fin (q + 1)) ∉ s.map (Fin.succEmb q) := by
        intro hs0
        rcases Finset.mem_map.1 hs0 with ⟨j, _, hj⟩
        simp at hj
      rw [Finset.sum_insert hs0, Finset.sum_map]
      simpa [gLift] using (homogeneousLift_combination_eq_zero_iff x).2 hg
    have hg_zero := (linearIndependent_iff'.1 hlift) (insert 0 (s.map (Fin.succEmb q))) gLift hzero
    simpa [gLift] using
      hg_zero i.succ (by exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, hi, rfl⟩))

/-- For points `x 0, x 1, ..., x q` in a `k`-module, affine independence is
equivalent to linear independence of the lifted vectors `(x 0, 1), ..., (x q, 1)` in `V × k`. -/
theorem affineIndependent_iff_linearIndependent_homogeneous_lift {q : ℕ}
    (x : Fin (q + 1) → V) :
    AffineIndependent k x ↔
      LinearIndependent k (homogeneousLift k ∘ x) :=
  (affineIndependent_iff_linearIndependent_tail_sub x).trans
    (linearIndependent_tail_sub_iff_linearIndependent_homogeneous_lift x)

end DivisionRingModule

section FiniteAffineIndependent

variable {k V P ι : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- A finite family of points is affinely independent exactly when each point lies outside
the affine span of the images of all the other indices. -/
theorem affineIndependent_iff_not_mem_affineSpan_image_others [Finite ι] (p : ι → P) :
    AffineIndependent k p ↔
      ∀ i : ι, p i ∉ affineSpan k (p '' {x | x ≠ i}) := by
  classical
  constructor
  · intro ha i
    have hdiff : (Set.univ \ ({i} : Set ι)) = {x | x ≠ i} := by
      ext x
      simp
    simpa [hdiff] using ha.notMem_affineSpan_sdiff i Set.univ
  · intro h_not_mem
    let _ : Fintype ι := Fintype.ofFinite ι
    exact
      Fintype.induction_empty_option
        (fun α β _ e hα q hq ↦ by
          have hq' :
              ∀ i : α, q (e i) ∉ affineSpan k ((q ∘ e) '' {x | x ≠ i}) := by
            intro i hi
            have hsubset :
                (q ∘ e) '' {x | x ≠ i} ⊆ q '' {x | x ≠ e i} := by
              rintro y ⟨j, hj, rfl⟩
              exact ⟨e j, by simpa using hj, rfl⟩
            exact hq (e i) ((affineSpan_mono k hsubset) hi)
          simpa [Function.comp_def] using (affineIndependent_equiv e).1 (hα (q ∘ e) hq'))
        (fun q _ ↦ affineIndependent_of_subsingleton k q)
        (fun α _ hα q hq ↦ by
          let q' : α → P := q ∘ some
          have hq' : ∀ i : α, q' i ∉ affineSpan k (q' '' {x | x ≠ i}) := by
            intro i hi
            have hsubset :
                q' '' {x | x ≠ i} ⊆ q '' {x | x ≠ some i} := by
              rintro y ⟨j, hj, rfl⟩
              exact ⟨some j, by simpa using hj, rfl⟩
            exact hq (some i) ((affineSpan_mono k hsubset) hi)
          have ha' : AffineIndependent k q' := hα q' hq'
          let e : α ≃ {x : Option α // x ≠ none} :=
            Equiv.optionSubtype none ⟨Equiv.refl _, rfl⟩
          have ha_subtype : AffineIndependent k (fun x : {x : Option α // x ≠ none} ↦ q x) := by
            simpa [q', e, Function.comp_def] using (affineIndependent_equiv e).1 ha'
          exact ha_subtype.affineIndependent_of_notMem_span <| by simpa using hq none)
        ι p h_not_mem

end FiniteAffineIndependent

/-- A nonempty affinely independent family in a real affine space gives an affine basis of
its span by lifting each point to that span. -/
noncomputable def AffineIndependent.affineBasisOnSpan {ι V P : Type*} [Nonempty ι] [AddCommGroup V]
    [Module ℝ V] [AffineSpace V P] {b : ι → P} (hb : AffineIndependent Real b) :
    AffineBasis ι Real (affineSpan Real (Set.range b)) := by
  classical
  let s : AffineSubspace Real P := affineSpan Real (Set.range b)
  let b' : ι → affineSpan Real (Set.range b) := fun i =>
    ⟨b i, subset_affineSpan Real (Set.range b) ⟨i, rfl⟩⟩
  have hb' : AffineIndependent Real b' := by
    have hinj : Function.Injective (s.subtype) := AffineSubspace.subtype_injective s
    have : AffineIndependent Real (s.subtype ∘ b') := by
      change AffineIndependent Real b
      exact hb
    exact (AffineMap.affineIndependent_iff (f := s.subtype) hinj).1 this
  have hrange :
      (((↑) : affineSpan Real (Set.range b) → P) ⁻¹' Set.range b) = Set.range b' := by
    ext z
    constructor
    · intro hz
      rcases hz with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      simpa [b'] using hi
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have htot : affineSpan Real (Set.range b') = ⊤ := by
    simpa [hrange] using (affineSpan_coe_preimage_eq_top (k := Real) (A := Set.range b))
  exact ⟨b', hb', htot⟩

/-- The span basis evaluates at each index to the corresponding original point lifted to the
affine span. -/
theorem AffineIndependent.affineBasisOnSpan_apply {ι V P : Type*} [Nonempty ι]
    [AddCommGroup V] [Module ℝ V] [AffineSpace V P] {b : ι → P}
    (hb : AffineIndependent ℝ b) (i : ι) :
    hb.affineBasisOnSpan i = ⟨b i, subset_affineSpan ℝ (Set.range b) ⟨i, rfl⟩⟩ :=
  rfl

/-- An affinely dependent finite family in a real module admits a nonzero coefficient
family whose total mass and weighted vector sum both vanish. -/
lemma exists_affine_relation_of_not_affineIndependent {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E]
    {p : ι → E} (h : ¬ AffineIndependent ℝ p) :
    ∃ μ : ι → Real,
      (∑ i, μ i = 0) ∧ (∑ i, μ i • p i = 0) ∧ (∃ i, μ i ≠ 0) := by
  classical
  by_contra hcontra
  have hprop :
      ∀ μ : ι → Real,
        (∑ i, μ i = 0) →
        Finset.univ.weightedVSub p μ = (0 : E) →
        ∀ i, μ i = 0 := by
    intro μ hsum hvs
    have hcomb : ∑ i, μ i • p i = (0 : E) := by
      have hcomb' :
          Finset.univ.weightedVSub p μ = ∑ i, μ i • p i := by
        simpa using
          (Finset.weightedVSub_eq_linear_combination (s := Finset.univ)
            (p := p) (w := μ) hsum)
      calc
        ∑ i, μ i • p i = Finset.univ.weightedVSub p μ := by
          symm
          exact hcomb'
        _ = 0 := hvs
    by_contra hnot
    have hne : ∃ i, μ i ≠ 0 := by
      by_contra hne
      have hne' : ∀ i, μ i = 0 := by
        simpa [not_exists] using hne
      exact hnot hne'
    exact hcontra ⟨μ, hsum, hcomb, hne⟩
  have h_aff : AffineIndependent ℝ p := by
    exact (affineIndependent_iff_of_fintype (k := ℝ) (p := p)).2 hprop
  exact h h_aff

/-- Linear independence of the lifted points `(1, p i)` from affine independence of `p`. -/
lemma AffineIndependent.linearIndependent_finCons_one {n d : Nat}
    {p : Fin (d + 1) → Fin n → ℝ} (hp : AffineIndependent ℝ p) :
    LinearIndependent ℝ (fun i => (Fin.cases (1 : ℝ) (p i) : Fin (n + 1) → ℝ)) := by
  classical
  let lift1 : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x => Fin.cases (1 : ℝ) x
  have hp' := (affineIndependent_iff (k := ℝ) (p := p)).1 hp
  refine (linearIndependent_iff' (R := ℝ) (v := fun i => lift1 (p i))).2 ?_
  intro s g hsum
  have hsum0' : (∑ i ∈ s, g i • lift1 (p i)) 0 = 0 := by
    simpa using congrArg (fun v => v 0) hsum
  have hsum0 : s.sum g = 0 := by
    simp [lift1] at hsum0'
    simpa using hsum0'
  have hsumP : ∑ i ∈ s, g i • p i = 0 := by
    ext j
    have hsumj : (∑ i ∈ s, g i • lift1 (p i)) (Fin.succ j) = 0 := by
      simpa using congrArg (fun v => v (Fin.succ j)) hsum
    simp [lift1] at hsumj
    simpa using hsumj
  exact hp' s g hsum0 hsumP

/-- For any `x ∈ C`, there are `d+1` affinely independent points of `C` with `x` as the first vertex,
where `d` is the finrank of the direction of `affineSpan ℝ C`. -/
lemma exists_affineIndependent_through_point
    {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AffineSpace V P] {C : Set P} {x : P} (hx : x ∈ C) :
    let d := Module.finrank ℝ (affineSpan ℝ C).direction
    ∃ p : Fin (d + 1) → P, p 0 = x ∧ (∀ i, p i ∈ C) ∧
      AffineIndependent ℝ p := by
  classical
  intro d
  let s : Set V := (fun y => y -ᵥ x) '' C
  have hdir : (affineSpan ℝ C).direction = Submodule.span ℝ s := by
    simpa [direction_affineSpan] using!
      (vectorSpan_eq_span_vsub_set_right (k := ℝ) (s := C) (p := x) hx)
  -- equality of finranks
  have hfinrank : Module.finrank ℝ ↥(Submodule.span ℝ s) =
      Module.finrank ℝ ↥(affineSpan ℝ C).direction := by
    have hlin : ↥(Submodule.span ℝ s) ≃ₗ[ℝ] ↥(affineSpan ℝ C).direction :=
      LinearEquiv.ofEq (Submodule.span ℝ s) (affineSpan ℝ C).direction hdir.symm
    simpa using (LinearEquiv.finrank_eq hlin)
  -- choose a spanning linearly independent family of vsub vectors
  obtain ⟨f, hfmem, _hfspan, hlin⟩ :=
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℝ) s)
  -- reindex to `Fin d`
  let g : Fin d → V := fun i => f (Fin.cast hfinrank.symm i)
  have hgmem : ∀ i, g i ∈ s := by
    intro i
    simpa [g] using hfmem (Fin.cast hfinrank.symm i)
  have hlin_g : LinearIndependent ℝ g :=
    hlin.comp (Fin.cast hfinrank.symm) (Fin.cast_injective _)
  -- pick points in C whose differences are g
  have hmem : ∀ i, ∃ y ∈ C, g i = y -ᵥ x := by
    intro i
    rcases hgmem i with ⟨y, hyC, hy⟩
    exact ⟨y, hyC, hy.symm⟩
  choose q hqC hqeq using hmem
  -- build the vertex family
  let p : Fin (d + 1) → P := Fin.cases x q
  have hp0 : p 0 = x := by simp [p]
  have hpC : ∀ i, p i ∈ C := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [p] using hx
    | succ i => simpa [p] using hqC i
  refine ⟨p, hp0, hpC, (affineIndependent_iff_linearIndependent_tail_vsub ℝ p).2 ?_⟩
  have htail : (fun i : Fin d => p i.succ -ᵥ p 0) = g := by
    funext i
    simpa [p] using (hqeq i).symm
  rw [htail]
  exact hlin_g
