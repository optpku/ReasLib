/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import ReasLib.MeasureTheory.Measure.ExactMass
public import ReasLib.MeasureTheory.Measure.RealCuts

/-!
# Equal-measure partitions

For a measure on a standard Borel space that vanishes on singletons, a measurable
set can be partitioned into any positive finite number of measurable pieces of
equal mass. The pieces can be given as a disjoint family or as the fibers of a
measurable classifier restricted to the original set.

Finite positive mass is divided by successive exact cuts. For infinite mass each
piece is chosen to have infinite mass, and for zero mass empty pieces are allowed.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
variable (μ : Measure E) [NullSingletonClass μ] {A : Set E} (n : ℕ+)

/-- If `μ A = 0`, then the constant classifier already gives an
equal-mass partition. -/
private lemma exists_measurable_fiber_partition_eq_of_measure_zero
    (hA : MeasurableSet A) (hA0 : μ A = 0) :
    ∃ f : E → Fin n, Measurable f ∧ ∀ i, μ.restrict A (f ⁻¹' {i}) = μ A / n := by
  refine ⟨fun _ ↦ 0, measurable_const, ?_⟩
  intro i
  by_cases hi : i = 0
  · -- The distinguished fiber is all of `A`, so its restricted mass is exactly `μ A = 0`.
    subst hi
    simp [Measure.restrict_apply' hA, hA0]
  · -- Every other fiber is empty because the classifier is constant.
    have hpre : (fun _ : E ↦ (0 : Fin n)) ⁻¹' ({i} : Set (Fin n)) = ∅ := by
      ext x
      simp [eq_comm, hi]
    simp [hpre, hA0]

/-- For a measure that vanishes on singletons on a standard Borel space, a measurable set `s`
of finite mass `(m : ENNReal) * r` admits a measurable classifier into `Fin m` for positive
`m`, with every fiber of mass `r` under the restriction to `s`. -/
lemma exists_measurable_fiber_partition_of_measure_eq_mul
    {m : ℕ} (hm : 0 < m) {s : Set E} (hs : MeasurableSet s) (hs_top : μ s ≠ ⊤) {r : ENNReal}
    (hr : μ s = (m : ENNReal) * r) :
    ∃ f : E → Fin m, Measurable f ∧ ∀ i, μ.restrict s (f ⁻¹' {i}) = r := by
  revert hm s hs hs_top r hr
  refine Nat.strong_induction_on m ?_
  intro m ih hm s hs hs_top r hr
  rcases m with _ | m
  · cases hm
  rcases m with _ | k
  · refine ⟨fun _ ↦ 0, measurable_const, ?_⟩
    intro i
    fin_cases i
    -- For `Fin 1`, the unique fiber is all of `s`, so its mass is exactly `r`.
    calc
      μ.restrict s ((fun _ : E ↦ (0 : Fin 1)) ⁻¹' ({0} : Set (Fin 1))) = μ.restrict s Set.univ := by
        congr 1
        ext x
        simp
      _ = μ s := by
        rw [Measure.restrict_apply' hs]
        simp
      _ = r := by simpa using hr
  · have hr_top : r ≠ ⊤ := by
      intro hr_top
      apply hs_top
      calc
        μ s = (((k + 2 : ℕ) : ENNReal)) * r := hr
        _ = ⊤ := by simp [hr_top]
    have hshare_le : r ≤ μ s := by
      have hone_le : (1 : ENNReal) ≤ (((k + 2 : ℕ) : ENNReal)) := by
        exact_mod_cast (show (1 : ℕ) ≤ k + 2 by omega)
      calc
        r = (1 : ENNReal) * r := by simp
        _ ≤ (((k + 2 : ℕ) : ENNReal)) * r := by
          gcongr
        _ = μ s := hr.symm
    obtain ⟨B, hB_subset, hB_meas, hBμ⟩ :=
      exists_measurable_subset_measure_eq_of_ne_top (μ := μ) (A := s) hs hs_top hshare_le
    have hs_diff : MeasurableSet (s \ B) := hs.diff hB_meas
    have hmass_split :
        (((k + 2 : ℕ) : ENNReal)) * r = (((k + 1 : ℕ) : ENNReal)) * r + r := by
      have hcast : (((k + 2 : ℕ) : ENNReal)) = (((k + 1 : ℕ) : ENNReal) + 1) := by
        calc
          (((k + 2 : ℕ) : ENNReal)) = ((((k + 1) + 1 : ℕ) : ENNReal)) := by
            congr
          _ = (((k + 1 : ℕ) : ENNReal) + 1) := by
            norm_num
      calc
        (((k + 2 : ℕ) : ENNReal)) * r = ((((k + 1 : ℕ) : ENNReal) + 1) * r) := by
          rw [hcast]
        _ = (((k + 1 : ℕ) : ENNReal)) * r + 1 * r := by rw [add_mul]
        _ = (((k + 1 : ℕ) : ENNReal)) * r + r := by simp
    have hs_diff_mass : μ (s \ B) = ((k + 1 : ℕ) : ENNReal) * r := by
      -- Removing one `r`-piece leaves exactly `(k + 1)` many `r`-pieces.
      have hB_ne_top : μ B ≠ ⊤ := by
        rw [hBμ]
        exact hr_top
      calc
        μ (s \ B) = μ s - μ B := by
          rw [measure_sdiff hB_subset hB_meas.nullMeasurableSet hB_ne_top]
        _ = ((((k + 2 : ℕ) : ENNReal)) * r) - r := by rw [hr, hBμ]
        _ = ((((k + 1 : ℕ) : ENNReal)) * r + r) - r := by rw [hmass_split]
        _ = (((k + 1 : ℕ) : ENNReal)) * r := ENNReal.add_sub_cancel_right hr_top
    have hs_diff_top : μ (s \ B) ≠ ⊤ := by
      rw [hs_diff_mass]
      exact ENNReal.mul_ne_top (by simp) hr_top
    obtain ⟨g, hg_meas, hg_mass⟩ :=
      ih (k + 1) (Nat.lt_succ_self (k + 1)) (Nat.succ_pos _)
        (s := s \ B) hs_diff hs_diff_top (r := r) hs_diff_mass
    classical
    let f : E → Fin (k + 2) := fun x ↦ if x ∈ B then 0 else Fin.succ (g x)
    have hsucc_meas : Measurable fun x ↦ Fin.succ (g x) := by
      exact (measurable_of_finite (fun j : Fin (k + 1) => Fin.succ j)).comp hg_meas
    have hf_meas : Measurable f := by
      exact Measurable.ite hB_meas measurable_const hsucc_meas
    refine ⟨f, hf_meas, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · -- The zero fiber is exactly the carved set `B`.
      calc
        μ.restrict s (f ⁻¹' ({0} : Set (Fin (k + 2)))) = μ.restrict s B := by
          congr 1
          ext x
          by_cases hx : x ∈ B
          · simp [f, hx]
          · have hsucc : Fin.succ (g x) ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero (g x)
            simp [f, hx, hsucc]
        _ = μ B := by
          rw [Measure.restrict_apply hB_meas]
          simp [Set.inter_eq_left.mpr hB_subset]
        _ = r := hBμ
    · intro j
      -- A successor fiber is the corresponding recursive fiber on the measurable remainder.
      calc
        μ.restrict s (f ⁻¹' ({Fin.succ j} : Set (Fin (k + 2)))) =
            μ.restrict s (Bᶜ ∩ g ⁻¹' ({j} : Set (Fin (k + 1)))) := by
          congr 1
          ext x
          by_cases hx : x ∈ B
          · have hsucc : (0 : Fin (k + 2)) ≠ Fin.succ j := by
              intro h
              exact Fin.succ_ne_zero j h.symm
            simp [f, hx, hsucc]
          · simp [f, hx]
        _ = μ.restrict (s \ B) (g ⁻¹' ({j} : Set (Fin (k + 1)))) := by
          rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs_diff]
          congr 1
          ext x
          simp [Set.sdiff_eq, and_assoc, and_comm]
        _ = r := hg_mass j

/-- A sigma-finite measure of infinite total mass that vanishes on singletons on a standard
Borel space admits a measurable classifier into `Fin m` for positive `m`, with every fiber
of infinite mass. -/
lemma exists_measurable_fiber_partition_eq_top_of_sigmaFinite {m : ℕ+} [SigmaFinite μ]
    (hμ_top : μ Set.univ = ⊤) :
    ∃ f : E → Fin m, Measurable f ∧ ∀ i, μ (f ⁻¹' {i}) = ⊤ := by
  classical
  -- Use a measurable `Nat`-classifier on
  -- countably many disjoint unit-mass pieces, followed by reduction modulo `m`.
  obtain ⟨s, hs_disj, hs_meas, hs_mass⟩ :=
    exists_pairwiseDisjoint_measure_eq_one_of_sigmaFinite (μ := μ) hμ_top
  let leftover : Set E := (⋃ n, s n)ᶜ
  have hleftover_meas : MeasurableSet leftover := (MeasurableSet.iUnion hs_meas).compl
  have hs_not_leftover : ∀ n, Disjoint (s n) leftover := by
    intro n
    exact (Set.subset_iUnion s n).disjoint_compl_right
  let witness : ∀ x, x ∉ leftover → ∃ n, x ∈ s n := by
    intro x hx
    have hx' : x ∈ ⋃ n, s n := by
      simpa [leftover] using hx
    simpa using Set.mem_iUnion.mp hx'
  let K : E → ℕ := fun x ↦
    if hx : x ∈ leftover then 0 else Nat.succ (Nat.find (witness x hx))
  have hK_zero : K ⁻¹' ({0} : Set ℕ) = leftover := by
    ext x
    by_cases hx : x ∈ leftover
    · simp [K, hx]
    · simp [K, hx]
  have hK_succ : ∀ n, K ⁻¹' ({n + 1} : Set ℕ) = s n := by
    intro n
    ext x
    constructor
    · intro hx
      by_cases hx_left : x ∈ leftover
      · have : (0 : ℕ) = n + 1 := by simpa [K, hx_left] using hx
        omega
      · have hfind_eq : Nat.find (witness x hx_left) = n := by
          have hx_eq : K x = n + 1 := by simpa using hx
          simpa [K, hx_left] using hx_eq
        simpa [hfind_eq] using Nat.find_spec (witness x hx_left)
    · intro hx
      have hx_left : x ∉ leftover := by
        intro hleft
        have : x ∈ ((s n) ∩ leftover : Set E) := ⟨hx, hleft⟩
        have hbot : ((s n) ∩ leftover : Set E) = ∅ := (hs_not_leftover n).eq_bot
        have hempty : x ∈ (∅ : Set E) := by rwa [hbot] at this
        exact hempty.elim
      have hfind_eq : Nat.find (witness x hx_left) = n := by
        have hfind_mem : x ∈ s (Nat.find (witness x hx_left)) := Nat.find_spec (witness x hx_left)
        by_contra hne
        have : x ∈ ((s (Nat.find (witness x hx_left))) ∩ s n : Set E) := ⟨hfind_mem, hx⟩
        have hbot : ((s (Nat.find (witness x hx_left))) ∩ s n : Set E) = ∅ := (hs_disj hne).eq_bot
        have hempty : x ∈ (∅ : Set E) := by rwa [hbot] at this
        exact hempty.elim
      simp [K, hx_left, hfind_eq]
  have hK_meas : Measurable K := by
    apply measurable_to_countable'
    intro k
    rcases k with _ | n
    · rw [hK_zero]
      exact hleftover_meas
    · rw [hK_succ n]
      exact hs_meas n
  let encode : ℕ → Fin m := fun
    | 0 => 0
    | n + 1 => ⟨n % m, Nat.mod_lt _ m.pos⟩
  have hencode_meas : Measurable encode := measurable_of_countable encode
  refine ⟨encode ∘ K, hencode_meas.comp hK_meas, ?_⟩
  intro i
  let stripe : ℕ → Set E := fun q ↦ s (i + q * m)
  have hstripe_disj : Pairwise (fun q r ↦ Disjoint (stripe q) (stripe r)) := by
    intro q r hqr
    exact hs_disj (by
      intro hEq
      apply hqr
      exact Nat.eq_of_mul_eq_mul_right m.pos (Nat.add_left_cancel hEq))
  have hstripe_meas : ∀ q, MeasurableSet (stripe q) := by
    intro q
    exact hs_meas (i + q * m)
  have hstripe_sub :
      (⋃ q, stripe q) ⊆ (encode ∘ K) ⁻¹' ({i} : Set (Fin m)) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨q, hq⟩
    have hKx : K x = i + q * m + 1 := by
      have hx' : x ∈ K ⁻¹' ({i + q * m + 1} : Set ℕ) := by
        rw [hK_succ (i + q * m)]
        simpa [stripe] using hq
      simpa using hx'
    have hmod : ((i + q * m) % m : ℕ) = i := by
      simpa [Nat.mod_eq_of_lt i.isLt] using Nat.add_mul_mod_self_left i q m
    simp [Function.comp, encode, hKx, hmod]
  have hstripe_top : μ (⋃ q, stripe q) = ⊤ := by
    have htsum : (∑' q : ℕ, (1 : ENNReal)) = ⊤ := by
      simpa using (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero)
    calc
      μ (⋃ q, stripe q) = ∑' q, μ (stripe q) := measure_iUnion hstripe_disj hstripe_meas
      _ = (∑' q : ℕ, (1 : ENNReal)) := by simp [stripe, hs_mass]
      _ = ⊤ := htsum
  exact measure_mono_top hstripe_sub hstripe_top

/-- A measurable set `A` of finite mass admits a measurable classifier whose fibers have mass
`μ A / n` under `μ.restrict A`. The constant classifier suffices when `μ A = 0`. For positive
mass, pieces are cut from successive measurable remainders. -/
private lemma exists_measurable_fiber_partition_eq_div_of_ne_top
    (hA : MeasurableSet A) (hA_top : μ A ≠ ⊤) :
    ∃ f : E → Fin n, Measurable f ∧ ∀ i, μ.restrict A (f ⁻¹' {i}) = μ A / n := by
  by_cases hA0 : μ A = 0
  · -- The finite branch still contains the degenerate zero-mass case, already handled above.
    exact exists_measurable_fiber_partition_eq_of_measure_zero μ n hA hA0
  -- the bounded branch is handled directly by recursive exact cuts on
  -- measurable remainders, not by transporting to a one-dimensional model first.
  have hn_ne_zero : ((n : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast n.ne_zero
  have hmass : μ A = (n : ENNReal) * (μ A / n) := by
    -- Choosing `r = μ A / n` matches the total finite mass of `A`.
    calc
      μ A = (μ A / n) * n := by
        rw [ENNReal.div_mul_cancel hn_ne_zero (by simp)]
      _ = (n : ENNReal) * (μ A / n) := by rw [mul_comm]
  obtain ⟨f, hf_meas, hf_mass⟩ :=
    exists_measurable_fiber_partition_of_measure_eq_mul (μ := μ) (m := n) n.pos hA hA_top
      (r := μ A / n) hmass
  refine ⟨f, hf_meas, ?_⟩
  intro i
  simpa using hf_mass i

/-- For a measure that vanishes on singletons on a standard Borel space, a measurable set of
infinite mass has a measurable subset such that the subset and its relative complement both
have infinite mass. -/
lemma exists_measurable_subset_measure_eq_top_compl_eq_top
    (hA : MeasurableSet A) (hA_top : μ A = ⊤) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ B = ⊤ ∧ μ (A \ B) = ⊤ := by
  let ν : Measure E := μ.restrict A
  have hν_top : ν Set.univ = ⊤ := by
    simpa [ν, hA_top] using (Measure.restrict_apply_univ (μ := μ) A)
  by_cases hσ : SigmaFinite ν
  · obtain ⟨f, hf, hmass⟩ :=
      exists_measurable_fiber_partition_eq_top_of_sigmaFinite (μ := ν) (m := (2 : ℕ+)) hν_top
    let B0 : Set E := f ⁻¹' ({0} : Set (Fin 2))
    let B : Set E := A ∩ B0
    have hB_subset : B ⊆ A := Set.inter_subset_left
    have hB_meas : MeasurableSet B := hA.inter (hf (measurableSet_singleton 0))
    have hB_top : μ B = ⊤ := by
      -- the `0`-fiber already has infinite mass for the restricted measure `ν`.
      have hzero : μ.restrict A (f ⁻¹' ({0} : Set (Fin 2))) = ⊤ := hmass 0
      rw [Measure.restrict_apply' hA, Set.inter_comm] at hzero
      exact hzero
    have hB0_compl :
        B0ᶜ = f ⁻¹' ({1} : Set (Fin 2)) := by
      have hsingleton : ({0} : Set (Fin 2))ᶜ = ({1} : Set (Fin 2)) := by
        ext i
        fin_cases i <;> simp
      let g : E → Fin 2 := f
      change g ⁻¹' (({0} : Set (Fin 2))ᶜ) = g ⁻¹' ({1} : Set (Fin 2))
      exact congrArg (Set.preimage g) hsingleton
    have hdiff : A \ B = A ∩ B0ᶜ := by
      ext y
      constructor
      · intro hy
        refine ⟨hy.1, ?_⟩
        intro hyB0
        exact hy.2 ⟨hy.1, hyB0⟩
      · intro hy
        refine ⟨hy.1, ?_⟩
        intro hyB
        exact hy.2 hyB.2
    have hdiff_top : μ (A \ B) = ⊤ := by
      -- inside `A`, the complement of the `0`-fiber is exactly the `1`-fiber.
      rw [hdiff, hB0_compl]
      have hone : μ.restrict A (f ⁻¹' ({1} : Set (Fin 2))) = ⊤ := hmass 1
      rw [Measure.restrict_apply' hA, Set.inter_comm] at hone
      exact hone
    exact ⟨B, hB_subset, hB_meas, hB_top, hdiff_top⟩
  · let ν : Measure E := μ.restrict A
    obtain ⟨x, hxLeft, hxRight⟩ :=
      exists_embeddingReal_cut_measure_eq_top_of_not_sigmaFinite (ν := ν) hσ
    let B0 : Set E := (embeddingReal E) ⁻¹' Set.Iic x
    let B : Set E := A ∩ B0
    have hB_subset : B ⊆ A := Set.inter_subset_left
    have hB_meas : MeasurableSet B :=
      hA.inter ((measurable_embeddingReal E) measurableSet_Iic)
    have hB_top : μ B = ⊤ := by
      -- pull the infinite closed-half-line mass back through `embeddingReal`.
      simpa [ν, B, B0, Measure.restrict_apply' hA, Set.inter_assoc, Set.inter_left_comm,
        Set.inter_comm] using hxLeft
    have hB0_compl : B0ᶜ = (embeddingReal E) ⁻¹' Set.Ioi x := by
      ext y
      simp [B0]
    have hdiff : A \ B = A ∩ B0ᶜ := by
      ext y
      constructor
      · intro hy
        refine ⟨hy.1, ?_⟩
        intro hyB0
        exact hy.2 ⟨hy.1, hyB0⟩
      · intro hy
        refine ⟨hy.1, ?_⟩
        intro hyB
        exact hy.2 hyB.2
    have hdiff_top : μ (A \ B) = ⊤ := by
      -- the remainder inside `A` is the pulled-back open right ray.
      rw [hdiff, hB0_compl]
      simpa [ν, B0, Measure.restrict_apply' hA, Set.inter_assoc, Set.inter_left_comm,
        Set.inter_comm] using hxRight
    exact ⟨B, hB_subset, hB_meas, hB_top, hdiff_top⟩

/-- For a measure that vanishes on singletons on a standard Borel space, an infinite-mass
measurable set admits a measurable classifier into `Fin m` for positive `m`, with every fiber
of infinite mass under the restriction to the set. -/
lemma exists_measurable_fiber_partition_of_measure_eq_top
    {m : ℕ} (hm : 0 < m) {s : Set E} (hs : MeasurableSet s) (hs_top : μ s = ⊤) :
    ∃ f : E → Fin m, Measurable f ∧ ∀ i, μ.restrict s (f ⁻¹' {i}) = ⊤ := by
  revert hm s hs hs_top
  refine Nat.strong_induction_on m ?_
  intro m ih hm s hs hs_top
  rcases m with _ | m
  · cases hm
  rcases m with _ | k
  · refine ⟨fun _ ↦ 0, measurable_const, ?_⟩
    intro i
    fin_cases i
    rw [Measure.restrict_apply' hs]
    simp [hs_top]
  · obtain ⟨B, hB_subset, hB_meas, hB_top, hs_diff_top⟩ :=
      exists_measurable_subset_measure_eq_top_compl_eq_top (μ := μ) (A := s) hs hs_top
    have hs_diff : MeasurableSet (s \ B) := hs.diff hB_meas
    obtain ⟨g, hg_meas, hg_mass⟩ :=
      ih (k + 1) (Nat.lt_succ_self (k + 1)) (Nat.succ_pos _)
        (s := s \ B) hs_diff hs_diff_top
    classical
    let f : E → Fin (k + 2) := fun x ↦ if x ∈ B then 0 else Fin.succ (g x)
    have hsucc_meas : Measurable fun x ↦ Fin.succ (g x) := by
      exact (measurable_of_finite (fun j : Fin (k + 1) => Fin.succ j)).comp hg_meas
    have hf_meas : Measurable f := by
      exact Measurable.ite hB_meas measurable_const hsucc_meas
    refine ⟨f, hf_meas, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · -- The zero fiber is the carved measurable subset `B`, which already has mass `∞`.
      calc
        μ.restrict s (f ⁻¹' ({0} : Set (Fin (k + 2)))) = μ.restrict s B := by
          congr 1
          ext x
          by_cases hx : x ∈ B
          · simp [f, hx]
          · have hsucc : Fin.succ (g x) ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero (g x)
            simp [f, hx, hsucc]
        _ = μ B := by
          rw [Measure.restrict_apply hB_meas]
          simp [Set.inter_eq_left.mpr hB_subset]
        _ = ⊤ := hB_top
    · intro j
      -- Every successor fiber comes from the recursive partition of the infinite remainder.
      calc
        μ.restrict s (f ⁻¹' ({Fin.succ j} : Set (Fin (k + 2)))) =
            μ.restrict s (Bᶜ ∩ g ⁻¹' ({j} : Set (Fin (k + 1)))) := by
          congr 1
          ext x
          by_cases hx : x ∈ B
          · have hsucc : (0 : Fin (k + 2)) ≠ Fin.succ j := by
              intro h
              exact Fin.succ_ne_zero j h.symm
            simp [f, hx, hsucc]
          · simp [f, hx]
        _ = μ.restrict (s \ B) (g ⁻¹' ({j} : Set (Fin (k + 1)))) := by
          rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs_diff]
          congr 1
          ext x
          simp [Set.sdiff_eq, and_assoc, and_comm]
        _ = ⊤ := hg_mass j

/-- An infinite-mass measurable set `A` admits a measurable classifier with each fiber of
mass `μ A / n` under `μ.restrict A`. The pieces are obtained by successively splitting off
infinite-mass subsets with infinite-mass remainders. -/
private lemma exists_measurable_fiber_partition_eq_div_of_eq_top
    (hA : MeasurableSet A) (hA_top : μ A = ⊤) :
    ∃ f : E → Fin n, Measurable f ∧ ∀ i, μ.restrict A (f ⁻¹' {i}) = μ A / n := by
  obtain ⟨f, hf_meas, hf_mass⟩ :=
    exists_measurable_fiber_partition_of_measure_eq_top (μ := μ) (m := n) n.pos hA hA_top
  have htop_div : (⊤ : ENNReal) / n = ⊤ := by
    simpa using ENNReal.top_div_of_ne_top (show ((n : ENNReal)) ≠ ⊤ by simp)
  refine ⟨f, hf_meas, ?_⟩
  intro i
  rw [hA_top, htop_div]
  exact hf_mass i

/-- For a measure that vanishes on singletons on a standard Borel space, a measurable set `A`
admits an equal-measure partition into `n` measurable pieces. A measurable classifier on the
whole space describes the pieces by its fibers under the restricted measure `μ.restrict A`. -/
theorem exists_measurable_fiber_partition_eq_of_nullSingletonClass
    (hA : MeasurableSet A) :
    ∃ f : E → Fin n, Measurable f ∧ ∀ i, μ.restrict A (f ⁻¹' {i}) = μ A / n := by
  by_cases hA0 : μ A = 0
  · -- Zero mass is the easy degenerate case: a constant classifier already works.
    exact exists_measurable_fiber_partition_eq_of_measure_zero μ n hA hA0
  · by_cases hA_top : μ A = ⊤
    · -- Infinite mass requires splitting into pieces that all have infinite mass.
      exact exists_measurable_fiber_partition_eq_div_of_eq_top μ n hA hA_top
    · -- The remaining branch is finite positive mass, handled by recursive exact cuts on `A`.
      exact exists_measurable_fiber_partition_eq_div_of_ne_top μ n hA hA_top

/-- For a measure that vanishes on singletons on a standard Borel space, a measurable set `A`
is the union of a pairwise disjoint family of `n` measurable sets each of mass `μ A / n`.
The indexed pieces may be empty. -/
theorem exists_pairwiseDisjoint_iUnion_eq_measure_eq_of_nullSingletonClass
    (hA : MeasurableSet A) :
    ∃ s : Fin n → Set E,
      (Pairwise fun i j ↦ Disjoint (s i) (s j)) ∧
      (∀ i, MeasurableSet (s i)) ∧
      (⋃ i, s i) = A ∧
      ∀ i, μ (s i) = μ A / n := by
  obtain ⟨f, hf, hμ⟩ := exists_measurable_fiber_partition_eq_of_nullSingletonClass μ n hA
  refine ⟨fun i ↦ A ∩ f ⁻¹' {i}, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have hix : f x = i := by simpa using hxi.2
    have hjx : f x = j := by simpa using hxj.2
    exact hij (hix.symm.trans hjx)
  · intro i
    exact hA.inter (hf (measurableSet_singleton i))
  · ext x
    simp
  · intro i
    simpa [Measure.restrict_apply' hA, Set.inter_comm] using hμ i

end MeasureTheory
