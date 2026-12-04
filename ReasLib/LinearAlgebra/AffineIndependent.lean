/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
-/

module
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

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
