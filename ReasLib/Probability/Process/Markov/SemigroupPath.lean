/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Interval.Finset.Nat
public import ReasLib.Probability.Kernel.Path
public import ReasLib.Probability.Process.Markov.PathLaw

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Path laws of Markov semigroups

On a standard Borel state space, transition kernels at successive time
gaps give a consistent family of finite-dimensional laws when the time
set is closed under ordered differences. The resulting path kernel
realizes the semigroup through the coordinate process, including its
conditional transition law given the generated history. For
nonnegative real times, these finite-dimensional laws determine a
unique path kernel and a unique path measure for any initial measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 14 and 17.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
variable (I : AddSubmonoid NNReal) (κt : I → Kernel E E) [IsMarkovSemigroup κt]
variable (hsub : ∀ ⦃s t : I⦄, s ≤ t → t.1 - s.1 ∈ I)

omit [StandardBorelSpace E] in
/-- The ordered-difference family cut out from the semigroup `κt`
satisfies the Chapman–Kolmogorov consistency relation. -/
private lemma orderedDifferenceFamilyConsistent :
    IsConsistentKernelFamily
      (fun {s t : I} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩) := by
  let hκ : IsMarkovSemigroup κt := inferInstance
  intro r s t hrs hst
  let rs : I := ⟨s.1 - r.1, hsub hrs.le⟩
  let st : I := ⟨t.1 - s.1, hsub hst.le⟩
  let rt : I := ⟨t.1 - r.1, hsub (hrs.le.trans hst.le)⟩
  have hsum : rs + st = rt := by
    apply Subtype.ext
    change s.1 - r.1 + (t.1 - s.1) = t.1 - r.1
    rw [add_comm]
    exact tsub_add_tsub_cancel
      (show s.1 ≤ t.1 from hst.le)
      (show r.1 ≤ s.1 from hrs.le)
  -- Proof comment: Chapman--Kolmogorov for the two consecutive time gaps collapses to the direct
  -- gap `t - r` after identifying the sum of the NNReal differences.
  have hcomp : κt st ∘ₖ κt rs = κt rt := by
    calc
      κt st ∘ₖ κt rs = κt (rs + st) := hκ.comp_eq rs st
      _ = κt rt := by rw [hsum]
  simpa [rs, st, rt] using hcomp

omit [IsMarkovSemigroup κt] in
/-- The finite-dimensional marginal at the singleton chain `j₀ = 0`
forces the derived transition kernel at time `0` to be `Kernel.id`. -/
private lemma transitionKernel_zero_eq_id_ofPathMarginals
    (κ : Kernel E (I → E))
    (hκ :
      ∀ (x : E) {n : ℕ} (j : Π _ : Finset.Iic n, I), ∀ hj : StrictMono j,
        j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 →
          (κ x).map (MeasureTheory.finiteCoordinateProjection j) =
            ProbabilityTheory.Kernel.finiteDimensional
              (fun {s t : I} hst ↦
                κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
              j hj x) :
    transitionKernel κ 0 = Kernel.id := by
  ext x s hs
  let j : Π _ : Finset.Iic 0, I := fun _ ↦ 0
  let e : (Π _ : Finset.Iic 0, E) ≃ᵐ E :=
    MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)
  have hj : StrictMono j := Subsingleton.strictMono _
  have hmap :
      ((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map e =
        (ProbabilityTheory.Kernel.finiteDimensional
          (fun {s t : I} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
          j hj x).map e := by
    exact congrArg (fun μ : Measure (Π _ : Finset.Iic 0, E) => μ.map e) (hκ x j hj rfl)
  have hmap' : (((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map e) s =
      ((ProbabilityTheory.Kernel.finiteDimensional
        (fun {s t : I} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
        j hj x).map e) s := by
    exact congrArg (fun μ : Measure E ↦ μ s) hmap
  have heval :
      e ∘ MeasureTheory.finiteCoordinateProjection j = fun ω : I → E ↦ ω 0 := by
    funext ω
    simp [j, e, MeasureTheory.finiteCoordinateProjection]
  have heMeasurable : Measurable e := by
    fun_prop
  have hleft :
      transitionKernel κ 0 x s = (((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map e) s := by
    rw [transitionKernel_apply]
    rw [Measure.map_map heMeasurable (MeasureTheory.measurable_finiteCoordinateProjection j), heval]
  have hright :
      ((ProbabilityTheory.Kernel.finiteDimensional
          (fun {s t : I} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
          j hj x).map e) s = s.indicator 1 x := by
    rw [ProbabilityTheory.Kernel.finiteDimensional_apply]
    simp [j, e, ProbabilityTheory.Kernel.finiteDimensionalMeasure_zero, hs]
  -- Transport the one-point finite-dimensional law through the unique-coordinate equivalence.
  calc
    transitionKernel κ 0 x s = (((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map e) s := hleft
    _ = ((ProbabilityTheory.Kernel.finiteDimensional
        (fun {s t : I} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
        j hj x).map e) s := hmap'
    _ = s.indicator 1 x := hright
    _ = (Kernel.id x) s := by
      by_cases hx : x ∈ s <;> simp [Kernel.id_apply, hs, hx]

/-- The canonical two-point chain starts at `0` and ends at `t`. -/
private def twoPointChain (t : I) : Π _ : Finset.Iic 1, I :=
  fun k ↦ if k.1 = 0 then 0 else t

/-- The first point of `twoPointChain t` is `0`. -/
private lemma twoPointChain_zero (t : I) :
    twoPointChain (I := I) t ⟨0, Finset.mem_Iic.2 (Nat.zero_le 1)⟩ = 0 := by
  simp [twoPointChain]

/-- The second point of `twoPointChain t` is `t`. -/
private lemma twoPointChain_one (t : I) :
    twoPointChain (I := I) t ⟨1, Finset.mem_Iic.2 le_rfl⟩ = t := by
  simp [twoPointChain]

/-- If `0 < t`, then the chain `0 < t` is strictly increasing. -/
private lemma twoPointChain_strictMono {t : I} (ht : 0 < t) :
    StrictMono (twoPointChain (I := I) t) := by
  intro a b hab
  have hab' : a.1 < b.1 := hab
  have ha_le : a.1 ≤ 1 := Finset.mem_Iic.mp a.2
  have hb_le : b.1 ≤ 1 := Finset.mem_Iic.mp b.2
  have ha : a.1 = 0 := by
    omega
  have hb : b.1 = 1 := by
    omega
  simpa [twoPointChain, ha, hb] using ht

omit [MeasurableSpace E] [StandardBorelSpace E] in
/-- The last coordinate of the two-point finite projection is evaluation
at time `t`. -/
private lemma finiteCoordinateProjection_twoPoint_last (t : I) :
    (fun ω : I → E ↦ (MeasureTheory.finiteCoordinateProjection (twoPointChain (I := I) t) ω)
      ⟨1, Finset.mem_Iic.2 le_rfl⟩) = fun ω : I → E ↦ ω t := by
  funext ω
  simp [MeasureTheory.finiteCoordinateProjection, twoPointChain]

omit [StandardBorelSpace E] in
/-- For the two-point chain `(0, t)`, the last-coordinate pushforward of
the canonical finite-dimensional kernel is exactly `κt t`. -/
private lemma twoPointFiniteDimensionalKernel_map_last
    (t : I) (ht : 0 < t) :
    (ProbabilityTheory.Kernel.finiteDimensional
        (fun {s t : I} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
        (twoPointChain (I := I) t)
        (twoPointChain_strictMono (I := I) ht)).map
        (fun z : Π _ : Finset.Iic 1, E ↦ z ⟨1, Finset.mem_Iic.2 le_rfl⟩) =
      κt t := by
  let K : ∀ ⦃s t : I⦄, s < t → Kernel E E :=
    fun {s t} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩
  let j : Π _ : Finset.Iic 1, I := twoPointChain (I := I) t
  let hj : StrictMono j := twoPointChain_strictMono (I := I) ht
  have h01 :
      j ⟨0, Finset.mem_Iic.2 (Nat.zero_le 1)⟩ <
        j ⟨1, Finset.mem_Iic.2 le_rfl⟩ := by
    exact hj (show
      (⟨0, Finset.mem_Iic.2 (Nat.zero_le 1)⟩ : Finset.Iic 1) <
        ⟨1, Finset.mem_Iic.2 le_rfl⟩ from Nat.lt_succ_self 0)
  have hKt : K h01 = κt t := by
    apply congrArg κt
    apply Subtype.ext
    simp [j, twoPointChain_zero, twoPointChain_one]
  -- The singleton initial history takes just one transition along the two-point chain.
  exact (Kernel.finiteDimensional_map_last_one K j hj
    (IsMarkovSemigroup.instIsMarkovKernel κt _)).trans hKt

omit [StandardBorelSpace E] in
/-- The two-point finite-dimensional marginal identifies the derived
transition kernel at time `t > 0` with the prescribed kernel `κt t`. -/
private lemma transitionKernel_eq_ofTwoPointMarginals
    (κ : Kernel E (I → E))
    (hκ :
      ∀ (x : E) {n : ℕ} (j : Π _ : Finset.Iic n, I), ∀ hj : StrictMono j,
        j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 →
          (κ x).map (MeasureTheory.finiteCoordinateProjection j) =
            ProbabilityTheory.Kernel.finiteDimensional
              (fun {s t : I} hst ↦
                κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
              j hj x)
    (t : I) (ht : 0 < t) :
    transitionKernel κ t = κt t := by
  let K : ∀ ⦃s t : I⦄, s < t → Kernel E E :=
    fun {s t} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩
  let j : Π _ : Finset.Iic 1, I := twoPointChain (I := I) t
  let hj : StrictMono j := twoPointChain_strictMono (I := I) ht
  let last : (Π _ : Finset.Iic 1, E) → E := fun z ↦ z ⟨1, Finset.mem_Iic.2 le_rfl⟩
  have hstart : j ⟨0, Finset.mem_Iic.2 (Nat.zero_le 1)⟩ = 0 := by
    simpa [j] using twoPointChain_zero (I := I) t
  have hmarg :
      ∀ x, (κ x).map (MeasureTheory.finiteCoordinateProjection j) =
        ProbabilityTheory.Kernel.finiteDimensional K j hj x := by
    intro x
    simpa [K] using hκ x j hj hstart
  have hkernel :
      (ProbabilityTheory.Kernel.finiteDimensional K j hj).map last = κt t := by
    simpa [K, j, hj, last] using
      (twoPointFiniteDimensionalKernel_map_last
        (I := I) (κt := κt) (hsub := hsub) t ht)
  ext x s hs
  have hmap :
      ((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map last =
        (ProbabilityTheory.Kernel.finiteDimensional K j hj x).map last := by
    exact congrArg (fun μ : Measure (Π _ : Finset.Iic 1, E) => μ.map last) (hmarg x)
  have hleft :
      transitionKernel κ t x s = (((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map last) s := by
    -- Proof comment: the last coordinate of the two-point projection is evaluation at time `t`.
    have hlastMeasurable : Measurable last := by
      fun_prop
    have hlastEval :
        last ∘ MeasureTheory.finiteCoordinateProjection j = fun ω : I → E ↦ ω t := by
      funext ω
      simpa [j, last] using
        congrFun (finiteCoordinateProjection_twoPoint_last (I := I) (E := E) t) ω
    rw [transitionKernel_apply, Measure.map_map hlastMeasurable
      (MeasureTheory.measurable_finiteCoordinateProjection j), hlastEval]
  have hright :
      ((ProbabilityTheory.Kernel.finiteDimensional K j hj x).map last) s = κt t x s := by
    have hkernelEval :
        ((ProbabilityTheory.Kernel.finiteDimensional K j hj).map last) x = (κt t) x := by
      exact congrArg (fun η : Kernel E E => η x) hkernel
    have hlastMeasurable : Measurable last := by
      fun_prop
    simpa [Kernel.map_apply, hlastMeasurable] using
      congrArg (fun μ : Measure E ↦ μ s) hkernelEval
  calc
    transitionKernel κ t x s = (((κ x).map (MeasureTheory.finiteCoordinateProjection j)).map last) s := hleft
    _ = ((ProbabilityTheory.Kernel.finiteDimensional K j hj x).map last) s := by
      rw [hmap]
    _ = κt t x s := by
      rw [hright]

/-- A nonzero time in an additive submonoid of `NNReal` is positive. -/
private lemma submonoidTime_pos_of_ne_zero (t : I) (ht : t ≠ 0) :
    0 < t := by
  -- Proof comment: an `NNReal` coordinate is positive exactly when it is not zero.
  have ht0 : (0 : NNReal) < t.1 := pos_iff_ne_zero.mpr fun h0 ↦
    ht (Subtype.ext (by simpa using h0))
  exact ht0

/-- On a standard Borel state space, a Markov semigroup on an additive submonoid `I` of
`NNReal` closed under ordered differences admits a Markov kernel on the full path space `I → E`.
For each initial state, the marginal along any finite strictly increasing chain starting at zero
is the iterated kernel law with successive time gaps. -/
theorem exists_pathKernel_of_markovSemigroup :
    ∃ κ : Kernel E (I → E),
      IsMarkovKernel κ ∧
        ∀ (x : E) {n : ℕ} (j : Π _ : Finset.Iic n, I), ∀ hj : StrictMono j,
          j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 →
            (κ x).map (MeasureTheory.finiteCoordinateProjection j) =
              ProbabilityTheory.Kernel.finiteDimensional
                (fun {s t : I} hst ↦
                  κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩)
                j hj x := by
  let K : ∀ ⦃s t : I⦄, s < t → Kernel E E :=
    fun {s t} hst ↦ κt ⟨t.1 - s.1, hsub (le_of_lt hst)⟩
  have hMarkov : ∀ {s t : I} (hst : s < t), IsMarkovKernel (K hst) := by
    intro s t hst
    infer_instance
  have hConsistent : IsConsistentKernelFamily K := by
    -- The ordered-difference family is exactly the consistent family from the helper lemma.
    simpa [K] using
      (orderedDifferenceFamilyConsistent (I := I) (κt := κt) (hsub := hsub))
  exact Kernel.exists_pathKernel
    (hBot := Subtype.orderBot (p := (I : Set NNReal)) I.zero_mem) K hMarkov hConsistent

/-- On a standard Borel state space, a Markov semigroup indexed by an additive submonoid of
`NNReal` closed under ordered differences admits a Markov path kernel whose pushforward by
evaluation at each time `t` is the prescribed kernel `κt t`. -/
theorem exists_pathKernel_with_semigroup_marginals
    (hsub : ∀ ⦃s t : I⦄, s ≤ t → t.1 - s.1 ∈ I) :
    ∃ κ : Kernel E (I → E),
      IsMarkovKernel κ ∧
        ∀ t : I, transitionKernel κ t = κt t := by
  rcases exists_pathKernel_of_markovSemigroup
      (I := I) (κt := κt) (hsub := hsub) with ⟨κ, hMarkov, hκ⟩
  refine ⟨κ, hMarkov, ?_⟩
  intro t
  by_cases ht : t = 0
  · -- The singleton-time marginal fixes the time-zero transition.
    simpa [ht, IsMarkovSemigroup.zero_eq (κ := κt)] using
      transitionKernel_zero_eq_id_ofPathMarginals
        (I := I) (κt := κt) (hsub := hsub) κ hκ
  · -- The positive-time case is reduced to the two-point marginal helper.
    have ht0 : 0 < t := submonoidTime_pos_of_ne_zero (I := I) t ht
    simpa using
      transitionKernel_eq_ofTwoPointMarginals
        (I := I) (κt := κt) (hsub := hsub) κ hκ t ht0

private theorem exists_historyChain (s : I) (F : Finset {r : I // r ≤ s}) :
    ∃ (n : ℕ) (p : Finset.Iic n → I), StrictMono p ∧
      p ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 ∧
      p ⟨n, Finset.mem_Iic.2 le_rfl⟩ = s ∧
      ∀ i ∈ F, ∃ k, p k = i.1 := by
  classical
  let G : Finset I := insert 0 (insert s (F.image Subtype.val))
  have hzero : 0 ∈ G := by simp [G]
  have hs : s ∈ G := by simp [G]
  have hle : ∀ r ∈ G, r ≤ s := by
    intro r hr
    change r ∈ insert 0 (insert s (F.image Subtype.val)) at hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (show (0 : NNReal) ≤ s.1 from zero_le)
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact le_rfl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    exact a.2
  let n := G.card - 1
  have hn : G.card = n + 1 := by
    have := Finset.card_pos.mpr ⟨0, hzero⟩
    dsimp [n]
    omega
  let e := (Finset.iicOrderIsoFin n).trans (G.orderIsoOfFin hn)
  let p : Finset.Iic n → I := fun k ↦ (e k).1
  have hp : StrictMono p := e.strictMono
  have hsurj : ∀ a ∈ G, ∃ i, p i = a := by
    intro a ha
    exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
  refine ⟨n, p, hp, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hsurj 0 hzero
    refine le_antisymm ?_ (show (0 : NNReal) ≤ (p _).1 from zero_le)
    exact (hp.monotone (show (0 : ℕ) ≤ k.1 from Nat.zero_le _)).trans_eq hk
  · obtain ⟨k, hk⟩ := hsurj s hs
    exact le_antisymm (hle _ (e _).2)
      (hk ▸ hp.monotone (show k.1 ≤ n from Finset.mem_Iic.mp k.2))
  · intro i hi
    exact hsurj i.1 (by simp [G, Finset.mem_image_of_mem Subtype.val hi])

omit [StandardBorelSpace E] in
private theorem pathHistoryCylinder_lintegral
    (path : Kernel E (I → E))
    (hpath : ∀ (x : E) {n : ℕ} (j : Finset.Iic n → I), ∀ hj : StrictMono j,
      j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 →
        (path x).map (finiteCoordinateProjection j) =
          Kernel.finiteDimensional (fun {a b : I} hab ↦ κt ⟨b.1 - a.1, hsub hab.le⟩)
            j hj x)
    (x : E) (s t : I) {A : Set E} (hA : MeasurableSet A)
    (F : Finset {r : I // r ≤ s}) (B : {r : I // r ≤ s} → Set E)
    (hB : ∀ r, MeasurableSet (B r)) :
    let C := {ω : I → E | ∀ r ∈ F, ω r.1 ∈ B r}
    ∫⁻ ω in C, (κt t (ω s)) A ∂path x =
      ∫⁻ ω in C, ((fun ω : I → E ↦ ω (t + s)) ⁻¹' A).indicator 1 ω ∂path x := by
  classical
  let C := {ω : I → E | ∀ r ∈ F, ω r.1 ∈ B r}
  let V := (fun ω : I → E ↦ ω (t + s)) ⁻¹' A
  have hV : MeasurableSet V := hA.preimage (measurable_pi_apply _)
  change (∫⁻ ω in C, (κt t (ω s)) A ∂path x) =
    ∫⁻ ω in C, V.indicator 1 ω ∂path x
  by_cases ht : t = 0
  · subst t
    apply lintegral_congr
    intro ω
    rw [IsMarkovSemigroup.zero_eq (κ := κt), Kernel.id_apply]
    by_cases h : ω s ∈ A <;> simp [V, Measure.dirac_apply' _ hA, h]
  have hst : s < t + s := by
    change s.1 < (t + s).1
    exact lt_add_of_pos_left _ (submonoidTime_pos_of_ne_zero I t ht)
  obtain ⟨n, p, hp, hp0, hps, hF⟩ := exists_historyChain I s F
  let j : Finset.Iic (n + 1) → I := fun i ↦
    if hi : i.1 ≤ n then p ⟨i.1, Finset.mem_Iic.2 hi⟩ else t + s
  have hj : StrictMono j := by
    intro i k hik
    have hik' : i.1 < k.1 := hik
    have hk' : k.1 ≤ n + 1 := Finset.mem_Iic.mp k.2
    have hi : i.1 ≤ n := by omega
    by_cases hk : k.1 ≤ n
    · simpa only [j, dite_eq_left hi, dite_eq_left hk] using
        (hp (show (⟨i.1, Finset.mem_Iic.2 hi⟩ : Finset.Iic n) <
          ⟨k.1, Finset.mem_Iic.2 hk⟩ from hik'))
    · simp only [j, dite_eq_left hi, dite_eq_right hk]
      calc
        p ⟨i.1, Finset.mem_Iic.2 hi⟩ ≤ p ⟨n, Finset.mem_Iic.2 le_rfl⟩ := hp.monotone hi
        _ < t + s := hps.trans_lt hst
  have hj0 : j ⟨0, Finset.mem_Iic.2 (Nat.zero_le _)⟩ = 0 := by
    simpa [j] using hp0
  have hjlast : j ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ = t + s := by simp [j]
  have hjprev : j ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ = s := by
    simpa [j] using hps
  let K : ∀ ⦃a b : I⦄, a < b → Kernel E E :=
    fun {a b} hab ↦ κt ⟨b.1 - a.1, hsub hab.le⟩
  have hK : ∀ {a b : I} (h : a < b), IsMarkovKernel (K h) :=
    fun {_ _} _ ↦ IsMarkovSemigroup.instIsMarkovKernel κt _
  let last : (Finset.Iic n → E) → E := fun z ↦ z ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let pre := (fun i : Finset.Iic n ↦
    j ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩)
  have hpref : StrictMono pre := fun i k hik ↦ hj (show i.1 < k.1 from hik)
  have hpref_eq : pre = p := by
    funext i
    simp [pre, j, Finset.mem_Iic.mp i.2]
  let μ := Kernel.finiteDimensional K pre hpref x
  have hμ : IsProbabilityMeasure μ :=
    (Kernel.finiteDimensional_isMarkov K (hMarkov := hK) pre hpref).isProbabilityMeasure x
  let step := Kernel.comap (κt t) last (measurable_pi_apply _)
  have hstep : IsMarkovKernel step := by dsimp [step]; infer_instance
  let g : (I → E) → Finset.Iic n → E := finiteCoordinateProjection p
  let g' : (I → E) → Finset.Iic (n + 1) → E := finiteCoordinateProjection j
  let e := Kernel.historySuccEquiv (E := E) n
  have hx : (path x).map g = μ := by
    calc
      (path x).map g = (path x).map (finiteCoordinateProjection pre) := by rw [hpref_eq]
      _ = μ := hpath x pre hpref (by rw [hpref_eq, hp0])
  have hsplit : (path x).map (e ∘ g') = μ ⊗ₘ step := by
    rw [← Measure.map_map e.measurable (measurable_finiteCoordinateProjection j)]
    change ((path x).map (finiteCoordinateProjection j)).map e = _
    rw [hpath x j hj hj0]
    have heq : K (hj (show
        (⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ : Finset.Iic (n + 1)) <
          ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ from Nat.lt_succ_self n)) = κt t := by
      apply congrArg κt
      apply Subtype.ext
      change (j _).1 - (j _).1 = t.1
      rw [hjlast, hjprev]
      exact add_tsub_cancel_right t.1 s.1
    change (Kernel.finiteDimensional K j hj x).map e = _
    rw [Kernel.finiteDimensional_map_historySuccEquiv K hK j hj x]
    rw [heq]
  have heval (ω : I → E) : e (g' ω) = (g ω, ω (t + s)) := by
    rw [show e = Kernel.historySuccEquiv n from rfl, Kernel.historySuccEquiv_apply]
    refine Prod.ext ?_ ?_
    · funext i
      change ω (pre i) = ω (p i)
      rw [hpref_eq]
    · change ω (j ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩) = _
      rw [hjlast]
  choose k hk using hF
  let D : Set (Finset.Iic n → E) := {z | ∀ r ∈ F, ∀ hr : r ∈ F, z (k r hr) ∈ B r}
  have hD : MeasurableSet D := by
    let D' : Set (Finset.Iic n → E) :=
      ⋂ r : F, (fun z : Finset.Iic n → E ↦ z (k r.1 r.2)) ⁻¹' B r.1
    have hD' : MeasurableSet D' :=
      MeasurableSet.iInter fun r ↦ (hB r.1).preimage (measurable_pi_apply _)
    have : D = D' := by ext z; simp [D, D', Set.mem_iInter]
    rwa [this]
  have hC : g ⁻¹' D = C := by
    ext ω
    simp [g, D, C, finiteCoordinateProjection, hk]
  have hrect : (e ∘ g') ⁻¹' (D ×ˢ A) = V ∩ C := by
    ext ω
    simp [Function.comp_apply, heval, ← hC, V, and_comm]
  rw [setLIntegral_indicator hV]
  change (∫⁻ ω in C, (κt t (ω s)) A ∂path x) = ∫⁻ _ in V ∩ C, 1 ∂path x
  rw [setLIntegral_one, ← hrect,
    ← Measure.map_apply (e.measurable.comp (measurable_finiteCoordinateProjection j)) (hD.prod hA),
    hsplit, Measure.compProd_apply_prod hD hA, ← hx,
    setLIntegral_map hD (step.measurable_coe hA) (measurable_finiteCoordinateProjection p), hC]
  simp [step, last, finiteCoordinateProjection, hps, Kernel.comap_apply]

omit [StandardBorelSpace E] in
private theorem markovProperty_of_historyCylinders {Ω : Type v} [MeasurableSpace Ω]
    (X : I → Ω → E) (hX : ∀ r, Measurable (X r)) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s t : I) {A : Set E} (hA : MeasurableSet A)
    (hcyl : ∀ (F : Finset {r : I // r ≤ s}) (B : {r : I // r ≤ s} → Set E),
      (∀ r, MeasurableSet (B r)) →
      let C := {ω | ∀ r ∈ F, X r.1 ω ∈ B r}
      ∫⁻ ω in C, (κt t (X s ω)) A ∂μ =
        ∫⁻ ω in C, (X (t + s) ⁻¹' A).indicator 1 ω ∂μ) :
    μ⟦X (t + s) ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[μ]
      fun ω ↦ (κt t (X s ω)).real A := by
  classical
  let R : Ω → ({r : I // r ≤ s} → E) := fun ω r ↦ X r.1 ω
  have hR : Measurable R := measurable_pi_iff.mpr fun r ↦ hX r.1
  have hm : generatedFiltrationSpace X s = MeasurableSpace.comap R inferInstance := by
    rw [show R = (fun ω (r : {r : I // r ≤ s}) ↦ X r.1 ω) from rfl,
      MeasurableSpace.comap_process_pi]
    simp only [generatedFiltrationSpace, iSup_subtype]
  let V := X (t + s) ⁻¹' A
  let f : Ω → ℝ≥0∞ := V.indicator 1
  let g : Ω → ℝ≥0∞ := fun ω ↦ κt t (X s ω) A
  have hf : Measurable f := measurable_const.indicator (hA.preimage (hX _))
  have hg : Measurable g := ((κt t).measurable_coe hA).comp (hX s)
  have hf1 (ω : Ω) : f ω ≤ 1 := by by_cases h : ω ∈ V <;> simp [f, h]
  have hg1 (ω : Ω) : g ω ≤ 1 := prob_le_one
  have hfin (q : Ω → ℝ≥0∞) (hq : ∀ ω, q ω ≤ 1) :
      ∫⁻ ω, q ω ∂μ ≠ ∞ := ne_of_lt <| lt_of_le_of_lt (lintegral_mono hq) (by simp)
  let ν := (μ.withDensity g).map R
  let ρ := (μ.withDensity f).map R
  have hν' : IsFiniteMeasure (μ.withDensity g) := isFiniteMeasure_withDensity (hfin g hg1)
  have hν : IsFiniteMeasure ν := (μ.withDensity g).isFiniteMeasure_map R
  let family : (r : {r : I // r ≤ s}) → Set (Set E) := fun _ ↦ {B | MeasurableSet B}
  have hagree : ∀ D ∈ squareCylinders family, ν D = ρ D := by
    rintro D ⟨F, B, hB, rfl⟩
    have hB' : ∀ r, MeasurableSet (B r) := fun r ↦ hB r (Set.mem_univ _)
    have hD : MeasurableSet ((F : Set {r : I // r ≤ s}).pi B) :=
      MeasurableSet.pi F.countable_toSet (fun r _ ↦ hB' r)
    rw [Measure.map_apply hR hD, Measure.map_apply hR hD,
      withDensity_apply _ (hD.preimage hR), withDensity_apply _ (hD.preimage hR)]
    exact hcyl F B hB'
  have heq : ν = ρ := by
    apply ext_of_generate_finite (squareCylinders family) generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ _ h₁ _ h₂ _ ↦ h₁.inter h₂) (by simp [family]))
      hagree
    apply hagree
    exact ⟨∅, fun _ ↦ Set.univ, by simp [family], by simp⟩
  have hle := generatedFiltrationSpace_le_ambient X hX s
  have hfs : (fun ω ↦ (f ω).toReal) = V.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases h : ω ∈ V <;> simp [f, h]
  have hfint := integrable_toReal_of_lintegral_ne_top hf.aemeasurable (hfin f hf1)
  have hgint := integrable_toReal_of_lintegral_ne_top hg.aemeasurable (hfin g hg1)
  have hgmeas : Measurable[generatedFiltrationSpace X s] (fun ω ↦ (g ω).toReal) :=
    (ENNReal.measurable_toReal.comp ((κt t).measurable_coe hA)).comp
      (Measurable.of_comap_le (present_le_generatedFiltrationSpace X s))
  change μ[V.indicator (fun _ ↦ (1 : ℝ)) | generatedFiltrationSpace X s] =ᵐ[μ]
    fun ω ↦ (g ω).toReal
  rw [← hfs]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hfint
    (fun _ _ _ ↦ hgint.integrableOn) (fun C hC _ ↦ ?_) hgmeas.stronglyMeasurable.aestronglyMeasurable).symm
  have hC' := hC
  rw [hm] at hC'
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hC'
  have h := congrArg (fun m : Measure ({r : I // r ≤ s} → E) ↦ m D) heq
  change ((μ.withDensity g).map R) D = ((μ.withDensity f).map R) D at h
  rw [Measure.map_apply hR hD, Measure.map_apply hR hD,
    withDensity_apply _ (hD.preimage hR), withDensity_apply _ (hD.preimage hR)] at h
  rw [integral_toReal hg.aemeasurable (Filter.Eventually.of_forall fun ω ↦ (hg1 ω).trans_lt (by simp)),
    integral_toReal hf.aemeasurable (Filter.Eventually.of_forall fun ω ↦ (hf1 ω).trans_lt (by simp)), h]

omit [StandardBorelSpace E] in
private theorem realization_map_paths {Ω : Type v} [MeasurableSpace Ω]
    (e : (I → E) ≃ᵐ Ω) (path : Kernel E (I → E)) [IsMarkovKernel path]
    (hmarginal : ∀ t, transitionKernel path t = κt t)
    (hcyl : ∀ (x : E) (s t : I) {A : Set E}, MeasurableSet A →
      ∀ (F : Finset {r : I // r ≤ s}) (B : {r : I // r ≤ s} → Set E),
      (∀ r, MeasurableSet (B r)) →
      let C := {ω : I → E | ∀ r ∈ F, ω r.1 ∈ B r}
      ∫⁻ ω in C, (κt t (ω s)) A ∂path x =
        ∫⁻ ω in C, ((fun ω : I → E ↦ ω (t + s)) ⁻¹' A).indicator 1 ω ∂path x) :
    ∃ X : I → Ω → E, ∃ P : E → ProbabilityMeasure Ω, IsMarkovProcessRealization κt P X := by
  let X : I → Ω → E := fun t ω ↦ e.symm ω t
  have hX (t : I) : Measurable (X t) := (measurable_pi_apply t).comp e.symm.measurable
  let P (x : E) : ProbabilityMeasure Ω :=
    ⟨(path x).map e, Measure.isProbabilityMeasure_map e.measurable.aemeasurable⟩
  refine ⟨X, P, IsMarkovProcessRealization.of_transition_eq inferInstance hX ?_ ?_⟩
  · intro x t
    change ((path x).map e).map (X t) = _
    rw [Measure.map_map (hX t) e.measurable]
    have ht : X t ∘ e = fun ω ↦ ω t := by funext ω; simp [X]
    rw [ht, ← transitionKernel_apply, hmarginal]
  · intro x A hA s t
    apply markovProperty_of_historyCylinders I κt X hX (P x : Measure Ω) s t hA
    intro F B hB
    let C : Set Ω := {ω | ∀ r ∈ F, X r.1 ω ∈ B r}
    have hC : MeasurableSet C := by
      have h : C = ⋂ r : F, X r.1.1 ⁻¹' B r.1 := by ext ω; simp [C]
      rw [h]
      exact MeasurableSet.iInter fun r ↦ (hB r.1).preimage (hX _)
    change (∫⁻ ω in C, (κt t (X s ω)) A ∂(path x).map e) =
      ∫⁻ ω in C, (X (t + s) ⁻¹' A).indicator 1 ω ∂(path x).map e
    have hg : Measurable (fun ω ↦ κt t (X s ω) A) :=
      ((κt t).measurable_coe hA).comp (hX s)
    have hf : Measurable ((X (t + s) ⁻¹' A).indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_const.indicator (hA.preimage (hX (t + s)))
    rw [setLIntegral_map hC hg e.measurable, setLIntegral_map hC hf e.measurable]
    have hV : e ⁻¹' (X (t + s) ⁻¹' A) = (fun ω : I → E ↦ ω (t + s)) ⁻¹' A := by
      ext ω
      simp [X]
    simpa [C, X, ← Set.indicator_comp_right, Pi.one_comp, hV] using hcyl x s t hA F B hB

/-- A Markov semigroup on an additive submonoid of nonnegative real times closed under
ordered differences admits a coordinatewise measurable Markov process realization on
a sample space in any universe. Its starting laws have the prescribed time marginals
and its conditional transitions given the full generated history follow the semigroup. -/
theorem exists_markovProcessRealization_of_orderedDifferences
    (hsub : ∀ ⦃s t : I⦄, s ≤ t → t.1 - s.1 ∈ I) :
    ∃ (Ω : Type v), ∃ _ : MeasurableSpace Ω,
      ∃ X : I → Ω → E, ∃ P : E → ProbabilityMeasure Ω,
        IsMarkovProcessRealization κt P X := by
  obtain ⟨path, hMarkov, hpath⟩ := exists_pathKernel_of_markovSemigroup I κt hsub
  have hmarginal (t : I) : transitionKernel path t = κt t := by
    by_cases ht : t = 0
    · simpa [ht, IsMarkovSemigroup.zero_eq (κ := κt)] using
        transitionKernel_zero_eq_id_ofPathMarginals I κt hsub path hpath
    · exact transitionKernel_eq_ofTwoPointMarginals I κt hsub path hpath t
        (submonoidTime_pos_of_ne_zero I t ht)
  let encode : (I → E) → ULift.{v} (I → ℝ) :=
    fun ω ↦ ULift.up (fun t ↦ embeddingReal E (ω t))
  have hinj : Function.Injective encode := by
    intro ω ξ h
    funext t
    exact (measurableEmbedding_embeddingReal E).injective (congrArg (fun z ↦ z.down t) h)
  let Ω := Set.range encode
  let e : (I → E) ≃ Ω := Equiv.ofInjective encode hinj
  let mΩ : MeasurableSpace Ω := MeasurableSpace.comap e.symm inferInstance
  let e' : @MeasurableEquiv (I → E) Ω _ mΩ :=
    { toEquiv := e
      measurable_toFun := Measurable.of_comap_le (by
        rw [MeasurableSpace.comap_comp, e.symm_comp_self, MeasurableSpace.comap_id])
      measurable_invFun := Measurable.of_comap_le le_rfl }
  exact ⟨Ω, mΩ, realization_map_paths I κt e' path hmarginal
    (pathHistoryCylinder_lintegral I κt hsub path hpath)⟩

/-- The ordered finite-dimensional kernel from a fixed initial state along the strictly
increasing tuple `times` applies the transition kernels `κ (t - s)` at successive times.
Its output is indexed by `Fin (n + 1)`. -/
@[expose] def markovSemigroupFiniteDimKernel (κ : NNReal → Kernel E E) {n : ℕ}
    (times : Fin (n + 1) → NNReal) (htimes : StrictMono times) :
    Kernel E (Fin (n + 1) → E) :=
  (Kernel.finiteDimensional (fun {s t : NNReal} _ ↦ κ (t - s))
    (times ∘ Finset.iicOrderIsoFin n) (htimes.comp (Finset.iicOrderIsoFin n).strictMono)).map
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ E) (Finset.iicOrderIsoFin n).toEquiv)

private abbrev iicTupleEquivFin (n : ℕ) :
    (Finset.Iic n → E) ≃ᵐ (Fin (n + 1) → E) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ E) (Finset.iicOrderIsoFin n).toEquiv

private theorem iicOrderIsoFin_zero (n : ℕ) :
    Finset.iicOrderIsoFin n ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 :=
  Fin.ext (by simp [Finset.iicOrderIsoFin])

private theorem exists_finChain {n : ℕ} (j : Finset.Iic n → NNReal) (hj : StrictMono j) :
    ∃ times : Fin (n + 1) → NNReal, StrictMono times ∧ times ∘ Finset.iicOrderIsoFin n = j := by
  refine ⟨j ∘ (Finset.iicOrderIsoFin n).symm, hj.comp (Finset.iicOrderIsoFin n).symm.strictMono, ?_⟩
  funext i
  exact congrArg j ((Finset.iicOrderIsoFin n).symm_apply_apply i)

omit [StandardBorelSpace E] in
private theorem map_finiteCoordinateProjectionFin_eq_iff {n : ℕ}
    (times : Fin (n + 1) → NNReal) (P : Measure (NNReal → E)) (Q : Measure (Finset.Iic n → E)) :
    P.map (finiteCoordinateProjectionFin times) = Q.map (iicTupleEquivFin (E := E) n) ↔
      P.map (finiteCoordinateProjection (times ∘ Finset.iicOrderIsoFin n)) = Q := by
  let e := iicTupleEquivFin (E := E) n
  have hprojection :
      e ∘ finiteCoordinateProjection (times ∘ Finset.iicOrderIsoFin n) =
        (finiteCoordinateProjectionFin times : (NNReal → E) → Fin (n + 1) → E) := by
    funext ω i
    change ω (times (Finset.iicOrderIsoFin n ((Finset.iicOrderIsoFin n).symm i))) = ω (times i)
    rw [OrderIso.apply_symm_apply]
  change P.map (finiteCoordinateProjectionFin times) = Q.map e ↔ _
  rw [← hprojection, ← Measure.map_map e.measurable (measurable_finiteCoordinateProjection _)]
  exact (e.map_measurableEquiv_injective).eq_iff

omit [StandardBorelSpace E] in
private theorem markovPathKernel_marginals_iff
    (κ : NNReal → Kernel E E) (pathKernel : Kernel E (NNReal → E)) :
    (∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
        times 0 = 0 → ∀ htimes : StrictMono times,
          pathKernel.map (finiteCoordinateProjectionFin times) =
            markovSemigroupFiniteDimKernel κ times htimes) ↔
    (∀ (x : E) {n : ℕ} (j : Finset.Iic n → NNReal) (hj : StrictMono j),
        j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 →
          (pathKernel x).map (finiteCoordinateProjection j) =
            Kernel.finiteDimensional (fun {s t : NNReal} _ ↦ κ (t - s)) j hj x) := by
  constructor
  · intro h x n j hj h0
    obtain ⟨times, htimes, rfl⟩ := exists_finChain j hj
    have hzero : times 0 = 0 := by
      simpa only [Function.comp_apply, iicOrderIsoFin_zero] using h0
    have hrow := congrArg (fun K : Kernel E (Fin (n + 1) → E) ↦ K x)
      (h times hzero htimes)
    rw [Kernel.map_apply _ (measurable_finiteCoordinateProjectionFin times),
      markovSemigroupFiniteDimKernel, Kernel.map_apply _ (iicTupleEquivFin (E := E) n).measurable]
      at hrow
    exact (map_finiteCoordinateProjectionFin_eq_iff times _ _).mp hrow
  · intro h n times h0 htimes
    apply Kernel.ext
    intro x
    rw [Kernel.map_apply _ (measurable_finiteCoordinateProjectionFin times),
      markovSemigroupFiniteDimKernel, Kernel.map_apply _ (iicTupleEquivFin (E := E) n).measurable]
    apply (map_finiteCoordinateProjectionFin_eq_iff times _ _).mpr
    exact h x (times ∘ Finset.iicOrderIsoFin n)
      (htimes.comp (Finset.iicOrderIsoFin n).strictMono)
      (by simpa only [Function.comp_apply, iicOrderIsoFin_zero] using h0)

omit [StandardBorelSpace E] in
private theorem markovPathMeasure_marginals_iff
    (κ : NNReal → Kernel E E) (μ : Measure E) (P : Measure (NNReal → E)) :
    (∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
        times 0 = 0 → ∀ htimes : StrictMono times,
          P.map (finiteCoordinateProjectionFin times) =
            markovSemigroupFiniteDimKernel κ times htimes ∘ₘ μ) ↔
    (∀ {n : ℕ} (j : Finset.Iic n → NNReal) (hj : StrictMono j),
        j ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩ = 0 →
          P.map (finiteCoordinateProjection j) =
            Kernel.finiteDimensionalMeasure μ (fun {s t : NNReal} _ ↦ κ (t - s)) j hj) := by
  have hmap {n : ℕ} (times : Fin (n + 1) → NNReal) (htimes : StrictMono times) :
      (Kernel.finiteDimensionalMeasure μ (fun {s t : NNReal} _ ↦ κ (t - s))
        (times ∘ Finset.iicOrderIsoFin n) (htimes.comp (Finset.iicOrderIsoFin n).strictMono)).map
          (iicTupleEquivFin (E := E) n) =
        markovSemigroupFiniteDimKernel κ times htimes ∘ₘ μ := by
    rw [Kernel.finiteDimensionalMeasure, Measure.map_comp μ _ (iicTupleEquivFin (E := E) n).measurable]
    rfl
  constructor
  · intro h n j hj h0
    obtain ⟨times, htimes, rfl⟩ := exists_finChain j hj
    have hzero : times 0 = 0 := by
      simpa only [Function.comp_apply, iicOrderIsoFin_zero] using h0
    apply (map_finiteCoordinateProjectionFin_eq_iff times _ _).mp
    rw [hmap times htimes]
    exact h times hzero htimes
  · intro h n times h0 htimes
    rw [← hmap times htimes]
    apply (map_finiteCoordinateProjectionFin_eq_iff times _ _).mpr
    exact h (times ∘ Finset.iicOrderIsoFin n) (htimes.comp (Finset.iicOrderIsoFin n).strictMono)
      (by simpa only [Function.comp_apply, iicOrderIsoFin_zero] using h0)

/-- A Markov semigroup indexed by nonnegative real time on a standard Borel state space
determines a unique Markov kernel on the full product path space. Its pushforward along
every strictly increasing finite time tuple starting at zero is the iterated transition kernel. -/
theorem existsUnique_markovPathKernel
    (κ : NNReal → Kernel E E) [IsMarkovSemigroup κ] :
    ∃! pathKernel : Kernel E (NNReal → E),
      IsMarkovKernel pathKernel ∧
        ∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
          times 0 = 0 → ∀ htimes : StrictMono times,
            pathKernel.map (finiteCoordinateProjectionFin times) =
              markovSemigroupFiniteDimKernel κ times htimes := by
  obtain ⟨pathKernel, hPath, hUnique⟩ := Kernel.existsUnique_pathKernel
    (fun {s t : NNReal} _ ↦ κ (t - s))
    (fun {_ _} _ ↦ inferInstance)
    (IsMarkovSemigroup.time_difference_kernels_consistent (inferInstance : IsMarkovSemigroup κ))
  refine ⟨pathKernel, ⟨hPath.1, (markovPathKernel_marginals_iff κ pathKernel).mpr hPath.2⟩, ?_⟩
  exact fun Q hQ ↦ hUnique Q ⟨hQ.1, (markovPathKernel_marginals_iff κ Q).mp hQ.2⟩

/-- For a Markov semigroup indexed by nonnegative real time on a standard Borel state space,
each initial probability measure `μ` determines a unique probability law on the full product
path space. Its marginal along each strictly increasing finite time tuple starting at zero is
the iterated transition kernel composed with `μ`. -/
theorem existsUnique_markovPathMeasure
    (κ : NNReal → Kernel E E) [IsMarkovSemigroup κ] (μ : Measure E)
    [IsProbabilityMeasure μ] :
    ∃! pathMeasure : Measure (NNReal → E),
      IsProbabilityMeasure pathMeasure ∧
        ∀ {n : ℕ} (times : Fin (n + 1) → NNReal),
          times 0 = 0 → ∀ htimes : StrictMono times,
            pathMeasure.map (finiteCoordinateProjectionFin times) =
              markovSemigroupFiniteDimKernel κ times htimes ∘ₘ μ := by
  obtain ⟨pathKernel, hPath, _⟩ := existsUnique_markovPathKernel κ
  obtain ⟨P, hP, hUnique⟩ := Kernel.existsUnique_pathMeasure_of_marginalKernel
    μ (fun {s t : NNReal} _ ↦ κ (t - s)) pathKernel
    ⟨hPath.1, (markovPathKernel_marginals_iff κ pathKernel).mp hPath.2⟩
  refine ⟨P, ⟨hP.1, (markovPathMeasure_marginals_iff κ μ P).mpr hP.2⟩, ?_⟩
  exact fun Q hQ ↦ hUnique Q ⟨hQ.1, (markovPathMeasure_marginals_iff κ μ Q).mp hQ.2⟩

end ProbabilityTheory
