/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Wasserstein.Basic
import ReasLib.Probability.Coupling.Finite
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Finite approximation for Wasserstein distance

For two probability laws with finite first moments on a complete second-countable
metric space, one measurable map to a finite subset can approximate both laws
with arbitrarily small mean displacement. The construction uses finitely many
representatives on a compact set and sends the complement to a fixed anchor.

Lifting a coupling of the finite pushforwards bounds the original Wasserstein
distance by the finite distance plus the two mean displacements. Extending
anchored 1-Lipschitz functions bounds the finite dual supremum by the ambient
dual supremum plus the same error.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
variable [CompleteSpace E] [SecondCountableTopology E]

/-- A finite first moment at the anchor yields a compact set containing
the anchor with both small outside mass and small outside first-moment tail. -/
private theorem existsCompactContaining_smallTail
    (x₀ : E) (μ : ProbabilityMeasure E)
    (hμ : Integrable (fun x ↦ dist x x₀) (μ : Measure E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ x₀ ∈ K ∧
      (μ : Measure E) Kᶜ ≤ ENNReal.ofReal ε ∧
      ∫ x in Kᶜ, dist x x₀ ∂(μ : Measure E) < ε := by
  have hlinTop :
      ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂(μ : Measure E) ≠ ∞ := by
    exact hμ.lintegral_lt_top.ne
  have hεenn_pos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hεenn_ne : ENNReal.ofReal ε ≠ 0 := ne_of_gt hεenn_pos
  rcases MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt
      (μ := (μ : Measure E)) (f := fun x ↦ ENNReal.ofReal (dist x x₀))
      hlinTop (ε := ENNReal.ofReal ε) hεenn_ne with
    ⟨δ, hδpos, hδsmall⟩
  rcases exists_between hδpos with ⟨δ', hδ'pos, hδ'lt⟩
  have htight : MeasureTheory.IsTightMeasureSet {(μ : Measure E)} :=
    MeasureTheory.isTightMeasureSet_singleton
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  have htarget_pos : 0 < min δ' (ENNReal.ofReal ε) := lt_min hδ'pos hεenn_pos
  rcases htight (min δ' (ENNReal.ofReal ε)) htarget_pos with ⟨K₀, hK₀compact, hK₀mass⟩
  let K : Set E := insert x₀ K₀
  have hKcompact : IsCompact K := hK₀compact.insert x₀
  have hKcompl_subset : Kᶜ ⊆ K₀ᶜ := by
    -- Proof comment: enlarging the compact core by the anchor only shrinks its complement.
    intro x hx
    exact (by simpa [K] using hx : x ≠ x₀ ∧ x ∉ K₀).2
  have hmass_lt_delta : (μ : Measure E) Kᶜ < δ := by
    -- Proof comment: the tightness bound is chosen strictly below the `δ` supplied by the
    -- absolute-continuity estimate for the nonnegative tail integral.
    calc
      (μ : Measure E) Kᶜ ≤ (μ : Measure E) K₀ᶜ := measure_mono hKcompl_subset
      _ ≤ min δ' (ENNReal.ofReal ε) := hK₀mass _ (by simp)
      _ ≤ δ' := min_le_left _ _
      _ < δ := hδ'lt
  have hmass : (μ : Measure E) Kᶜ ≤ ENNReal.ofReal ε := by
    -- Proof comment: the same tightness choice also forces the outside mass below `ε`.
    calc
      (μ : Measure E) Kᶜ ≤ (μ : Measure E) K₀ᶜ := measure_mono hKcompl_subset
      _ ≤ min δ' (ENNReal.ofReal ε) := hK₀mass _ (by simp)
      _ ≤ ENNReal.ofReal ε := min_le_right _ _
  have hlinTail :
      ∫⁻ x in Kᶜ, ENNReal.ofReal (dist x x₀) ∂(μ : Measure E) < ENNReal.ofReal ε :=
    hδsmall Kᶜ hmass_lt_delta
  have htail : ∫ x in Kᶜ, dist x x₀ ∂(μ : Measure E) < ε := by
    have hμrestrict :
        Integrable (fun x ↦ dist x x₀) ((μ : Measure E).restrict Kᶜ) := hμ.restrict
    have hnonneg :
        0 ≤ᵐ[(μ : Measure E).restrict Kᶜ] fun x ↦ dist x x₀ :=
      Filter.Eventually.of_forall fun _ ↦ dist_nonneg
    have htail_eq :
        ENNReal.ofReal (∫ x in Kᶜ, dist x x₀ ∂(μ : Measure E)) =
          ∫⁻ x in Kᶜ, ENNReal.ofReal (dist x x₀) ∂(μ : Measure E) := by
      simpa using
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (μ := ((μ : Measure E).restrict Kᶜ)) hμrestrict hnonneg)
    have htail_ofReal :
        ENNReal.ofReal (∫ x in Kᶜ, dist x x₀ ∂(μ : Measure E)) < ENNReal.ofReal ε := by
      rw [htail_eq]
      exact hlinTail
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 htail_ofReal
  exact ⟨K, hKcompact, by simp [K], hmass, htail⟩

/-- The two first-moment hypotheses yield one common compact core
containing the anchor with small outside mass and small outside tails for both laws. -/
private theorem existsCompactCore_smallTail
    (x₀ : E) (P Q : ProbabilityMeasure E)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ x₀ ∈ K ∧
      (P : Measure E) Kᶜ ≤ ENNReal.ofReal ε ∧
      (Q : Measure E) Kᶜ ≤ ENNReal.ofReal ε ∧
      ∫ x in Kᶜ, dist x x₀ ∂(P : Measure E) < ε ∧
      ∫ x in Kᶜ, dist x x₀ ∂(Q : Measure E) < ε := by
  rcases existsCompactContaining_smallTail x₀ P hP hε with
    ⟨Kp, hKpcompact, hx₀p, hPmass, hPtail⟩
  rcases existsCompactContaining_smallTail x₀ Q hQ hε with
    ⟨Kq, hKqcompact, hx₀q, hQmass, hQtail⟩
  refine ⟨Kp ∪ Kq, hKpcompact.union hKqcompact, by simp [hx₀p, hx₀q], ?_, ?_, ?_, ?_⟩
  · -- Proof comment: taking the union only shrinks the complement, so the outside mass for `P`
    -- remains bounded by the already established `Kp` estimate.
    calc
      (P : Measure E) (Kp ∪ Kq)ᶜ ≤ (P : Measure E) Kpᶜ := by
        refine measure_mono ?_
        intro x hx hxKp
        exact hx (Or.inl hxKp)
      _ ≤ ENNReal.ofReal ε := hPmass
  · -- Proof comment: the same complement monotonicity gives the outside mass estimate for `Q`.
    calc
      (Q : Measure E) (Kp ∪ Kq)ᶜ ≤ (Q : Measure E) Kqᶜ := by
        refine measure_mono ?_
        intro x hx hxKq
        exact hx (Or.inr hxKq)
      _ ≤ ENNReal.ofReal ε := hQmass
  · -- Proof comment: since the distance integrand is nonnegative, shrinking the complement can
    -- only decrease the `P`-tail integral.
    have hmono :
        ∫ x in (Kp ∪ Kq)ᶜ, dist x x₀ ∂(P : Measure E) ≤
          ∫ x in Kpᶜ, dist x x₀ ∂(P : Measure E) := by
      refine MeasureTheory.integral_mono_measure ?_ ?_ (hP.restrict)
      · exact Measure.restrict_mono (by
          intro x hx hxKp
          exact hx (Or.inl hxKp)) le_rfl
      · exact Filter.Eventually.of_forall fun _ ↦ dist_nonneg
    exact lt_of_le_of_lt hmono hPtail
  · -- Proof comment: the `Q`-tail is controlled by the same monotonicity argument.
    have hmono :
        ∫ x in (Kp ∪ Kq)ᶜ, dist x x₀ ∂(Q : Measure E) ≤
          ∫ x in Kqᶜ, dist x x₀ ∂(Q : Measure E) := by
      refine MeasureTheory.integral_mono_measure ?_ ?_ (hQ.restrict)
      · exact Measure.restrict_mono (by
          intro x hx hxKq
          exact hx (Or.inr hxKq)) le_rfl
      · exact Filter.Eventually.of_forall fun _ ↦ dist_nonneg
    exact lt_of_le_of_lt hmono hQtail

/-- A compact core admits a measurable finite-range representative map
that fixes the tail at the anchor and approximates the identity within `δ` on the core. -/
private theorem existsFiniteRangeRepresentativeMap
    (x₀ : E) {K : Set E} (hK : IsCompact K) (hx₀K : x₀ ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : E → E, Measurable ρ ∧ Set.Finite (Set.range ρ) ∧
      (∀ x, ρ x ∈ K) ∧ ρ x₀ = x₀ ∧
      (∀ x ∈ K, dist (ρ x) x < δ) ∧
      (∀ x ∈ Kᶜ, ρ x = x₀) := by
  classical
  rcases hK.finite_cover_balls hδ with ⟨s, hsK, hsfin, hcover⟩
  let t : Set E := insert x₀ s
  have htfin : t.Finite := hsfin.insert x₀
  let l : List E := htfin.toFinset.toList
  let e : ℕ → E := fun n ↦ if h : n < l.length then l[n] else x₀
  let g : MeasureTheory.SimpleFunc E E := MeasureTheory.SimpleFunc.nearestPt e l.length
  let ρ : E → E := Set.piecewise K g fun _ ↦ x₀
  have hKmeas : MeasurableSet K := hK.measurableSet
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Proof comment: the representative map is measurable because it is a simple-function
    -- quantizer on `K` and constant on the tail.
    exact Measurable.piecewise hKmeas g.measurable measurable_const
  · -- Proof comment: the representative map only takes values among the finite simple-function
    -- range together with the anchor.
    refine ((MeasureTheory.SimpleFunc.finite_range g).union (Set.finite_singleton x₀)).subset ?_
    rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · left
      exact ⟨x, by simp [ρ, hx]⟩
    · right
      simp [ρ, hx]
  · intro x
    by_cases hx : x ∈ K
    · -- Proof comment: inside the compact core, the nearest-point simple function lands in the
      -- finite representative set chosen from `K`.
      have hg_mem : g x ∈ t := by
        let n := MeasureTheory.SimpleFunc.nearestPtInd e l.length x
        have hn : n ≤ l.length := MeasureTheory.SimpleFunc.nearestPtInd_le e l.length x
        have hg_eq : g x = e n := by
          simp [g, n, MeasureTheory.SimpleFunc.nearestPt]
        by_cases hnlt : n < l.length
        · have hnMemList : l[n] ∈ l := by
            simpa using (List.getElem_mem (l := l) (i := n))
          have hnMemFin : l[n] ∈ htfin.toFinset := by
            simpa [l] using (Finset.mem_toList.mp hnMemList : l[n] ∈ htfin.toFinset)
          have hnMemT : l[n] ∈ t := (Set.Finite.mem_toFinset htfin).1 hnMemFin
          simpa [hg_eq, e, hnlt] using hnMemT
        · have hnEq : n = l.length := le_antisymm hn (Nat.not_lt.mp hnlt)
          have hx₀t : x₀ ∈ t := by simp [t]
          simpa [hg_eq, e, hnlt, hnEq] using hx₀t
      have hρx : ρ x = g x := by simp [ρ, hx]
      have hg_mem' : g x = x₀ ∨ g x ∈ s := by
        simpa [t] using hg_mem
      cases hg_mem' with
      | inl hgx =>
          simpa [hρx, hgx] using hx₀K
      | inr hgs =>
          simpa [hρx] using hsK hgs
    · -- Proof comment: outside the core, the map is forced to the anchored tail representative.
      simpa [ρ, hx] using hx₀K
  · -- Proof comment: the anchor is in the core, and the nearest-point rule keeps it fixed
    -- because `x₀` itself is one of the representatives.
    have hx₀t : x₀ ∈ t := by simp [t]
    have hx₀MemList : x₀ ∈ l := by
      simpa [l] using
        (Finset.mem_toList.mpr ((Set.Finite.mem_toFinset htfin).2 hx₀t) :
          x₀ ∈ htfin.toFinset.toList)
    have hx₀idx : l.idxOf x₀ < l.length := List.idxOf_lt_length_iff.2 hx₀MemList
    have hx₀e : e (l.idxOf x₀) = x₀ := by
      simpa [e, hx₀idx] using (List.idxOf_get hx₀idx)
    have hzero :
        edist (g x₀) x₀ ≤ 0 := by
      calc
        edist (g x₀) x₀ ≤ edist (e (l.idxOf x₀)) x₀ := by
          simpa [g] using
            (MeasureTheory.SimpleFunc.edist_nearestPt_le e x₀
              (k := l.idxOf x₀) (N := l.length) (Nat.le_of_lt hx₀idx))
        _ = 0 := by simp [hx₀e]
    have hzero_eq : edist (g x₀) x₀ = 0 := le_antisymm hzero bot_le
    have hgx₀ : g x₀ = x₀ := by
      exact edist_eq_zero.1 hzero_eq
    simpa [ρ, hx₀K, hgx₀]
  · intro x hxK
    -- Proof comment: compactness supplied a finite `δ`-net of `K`, and the nearest-point simple
    -- function is at least as close as the net point covering `x`.
    rcases Set.mem_iUnion₂.1 (hcover hxK) with ⟨y, hyS, hyBall⟩
    have hyT : y ∈ t := by
      exact Or.inr hyS
    have hyMemList : y ∈ l := by
      simpa [l] using
        (Finset.mem_toList.mpr ((Set.Finite.mem_toFinset htfin).2 hyT) :
          y ∈ htfin.toFinset.toList)
    have hk : l.idxOf y < l.length := List.idxOf_lt_length_iff.2 hyMemList
    have hye : e (l.idxOf y) = y := by
      simpa [e, hk] using (List.idxOf_get hk)
    have hnearestENN :
        edist (g x) x ≤ edist y x := by
      calc
        edist (g x) x ≤ edist (e (l.idxOf y)) x := by
          simpa [g] using
            (MeasureTheory.SimpleFunc.edist_nearestPt_le e x
              (k := l.idxOf y) (N := l.length) (Nat.le_of_lt hk))
        _ = edist y x := by rw [hye]
    have hnearest :
        dist (g x) x ≤ dist y x := by
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1
        (by simpa [edist_dist] using hnearestENN)
    have hgx : ρ x = g x := by simp [ρ, hxK]
    exact lt_of_le_of_lt (by simpa [hgx] using hnearest) (by simpa [dist_comm] using hyBall)
  · intro x hxK
    -- Proof comment: by construction, the tail cell is collapsed to the anchor.
    simpa [ρ] using
      (Set.piecewise_eq_of_notMem (s := K) (f := g) (g := fun _ ↦ x₀) hxK)

/-- The fibers of a measurable finite-range map form a measurable
finite partition of the ambient space. -/
private theorem measurableFiberPartition_of_finiteRange
    {ρ : E → E} (hρmeas : Measurable ρ) (hρfin : Set.Finite (Set.range ρ)) :
    ∃ t : Set E, t.Finite ∧ ∃ A : t → Set E,
      (∀ y, MeasurableSet (A y)) ∧
      (Pairwise fun y z ↦ Disjoint (A y) (A z)) ∧
      (∀ x, ∃ y, x ∈ A y) ∧
      (∀ y, A y = ρ ⁻¹' {y.1}) := by
  refine ⟨Set.range ρ, hρfin, fun y ↦ ρ ⁻¹' {y.1}, ?_, ?_, ?_, ?_⟩
  · -- Proof comment: each fiber is measurable as the preimage of a singleton.
    intro y
    exact hρmeas (measurableSet_singleton y.1)
  · -- Proof comment: distinct fibers are disjoint because a point cannot take two different
    -- values under a function.
    intro y z hyz
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    have hyx : ρ x = y.1 := by simpa using hx
    have hzx : ρ x = z.1 := by simpa using hy
    exact hyz (Subtype.ext (hyx.symm.trans hzx))
  · -- Proof comment: every point belongs to the fiber of its own image.
    intro x
    refine ⟨⟨ρ x, ⟨x, rfl⟩⟩, ?_⟩
    simp
  · intro y
    rfl

/-- A compact core admits finitely many measurable representative cells,
with one distinguished tail cell at the anchor and cellwise `δ`-control on the core. -/
private theorem existsFiniteRepresentativePartition_withTailCell
    (x₀ : E) {K : Set E} (hK : IsCompact K) (hx₀K : x₀ ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Set E, ∃ htfin : t.Finite, ∃ hx₀t : x₀ ∈ t, ∃ A : t → Set E,
      (∀ y, MeasurableSet (A y)) ∧
      (Pairwise fun y z ↦ Disjoint (A y) (A z)) ∧
      (∀ x, ∃ y, x ∈ A y) ∧
      Kᶜ ⊆ A ⟨x₀, hx₀t⟩ ∧
      (∀ y x, x ∈ A y → x ∈ K → dist y.1 x < δ) := by
  obtain ⟨ρ, hρmeas, hρfin, hρK, hρx₀, hρapprox, hρtail⟩ :=
    existsFiniteRangeRepresentativeMap x₀ hK hx₀K hδ
  let t : Set E := Set.range ρ
  let A : t → Set E := fun y ↦ ρ ⁻¹' {y.1}
  have htfin : t.Finite := hρfin
  have hx₀t : x₀ ∈ t := ⟨x₀, hρx₀⟩
  refine ⟨t, htfin, hx₀t, A, ?_, ?_, ?_, ?_, ?_⟩
  · -- Proof comment: the partition cells are measurable fibers of the representative map.
    intro y
    exact hρmeas (measurableSet_singleton y.1)
  · -- Proof comment: distinct fibers are disjoint.
    intro y z hyz
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    have hyx : ρ x = y.1 := by simpa [A] using hx
    have hzx : ρ x = z.1 := by simpa [A] using hy
    exact hyz (Subtype.ext (hyx.symm.trans hzx))
  · -- Proof comment: every point belongs to the fiber of its own image.
    intro x
    refine ⟨⟨ρ x, ⟨x, rfl⟩⟩, ?_⟩
    simp [A]
  · -- Proof comment: outside the compact core, the representative map is constantly `x₀`,
    -- so those points lie in the anchor fiber.
    intro x hxK
    simpa [A, hρtail x hxK] using hρtail x hxK
  · intro y x hxA hxK
    -- Proof comment: on the compact core, membership in a fiber identifies the representative
    -- with the value of `ρ`, so the cellwise error bound comes directly from the quantizer.
    have hxρ : ρ x = y.1 := by simpa [A] using hxA
    simpa [hxρ] using hρapprox x hxK

/-- The compact-core quantizer can be repackaged as a measurable map to
one finite subtype, with small mean approximation error under both laws. -/
public theorem existsFiniteRangeRepresentativeWithSmallMeanError
    (x₀ : E) (P Q : ProbabilityMeasure E)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set E, ∃ htfin : t.Finite, ∃ hx₀t : x₀ ∈ t, ∃ ρ : E → t,
      Measurable ρ ∧
      ρ x₀ = ⟨x₀, hx₀t⟩ ∧
      ∫ x, dist x (ρ x).1 ∂(P : Measure E) < ε ∧
      ∫ x, dist x (ρ x).1 ∂(Q : Measure E) < ε := by
  let η : ℝ := ε / 2
  have hη : 0 < η := by
    dsimp [η]
    linarith
  rcases existsCompactCore_smallTail x₀ P Q hP hQ (ε := η) hη with
    ⟨K, hKcompact, hx₀K, hPKcompl, hQKcompl, hPtail, hQtail⟩
  obtain ⟨ρbase, hρbase_meas, hρbase_fin, hρbase_memK, hρbase_x₀, hρbase_approx, hρbase_tail⟩ :=
    existsFiniteRangeRepresentativeMap x₀ hKcompact hx₀K hη
  let t : Set E := Set.range ρbase
  have htfin : t.Finite := hρbase_fin
  have hx₀t : x₀ ∈ t := ⟨x₀, hρbase_x₀⟩
  let ρ : E → t := fun x ↦ ⟨ρbase x, ⟨x, rfl⟩⟩
  have hρmeas : Measurable ρ := by
    -- Proof comment: the ambient quantizer is already measurable, and the subtype target is
    -- obtained by bundling the finite-range membership proof.
    exact hρbase_meas.subtype_mk
  have hρx₀ : ρ x₀ = ⟨x₀, hx₀t⟩ := by
    -- Proof comment: the underlying representative fixes the anchor, so the subtype-valued map
    -- fixes the distinguished anchor point as well.
    apply Subtype.ext
    simp [ρ, hρbase_x₀]
  have hρdist_meas :
      Measurable fun x ↦ dist x (ρ x).1 := by
    exact measurable_id.dist (measurable_subtype_coe.comp hρmeas)
  have hρdist_le :
      ∀ x, dist x (ρ x).1 ≤ η + dist x x₀ := by
    intro x
    by_cases hx : x ∈ K
    · -- Proof comment: on the compact core, the quantizer error is uniformly smaller than `η`.
      have happrox : dist x (ρ x).1 < η := by
        simpa [ρ, dist_comm] using hρbase_approx x hx
      have hdist_nonneg : 0 ≤ dist x x₀ := dist_nonneg
      linarith
    · -- Proof comment: outside the core, the map is exactly the anchor, so the error equals the
      -- anchored distance.
      have htail : ρbase x = x₀ := hρbase_tail x hx
      have hdist_eq : dist x (ρ x).1 = dist x x₀ := by
        simp [ρ, htail]
      rw [hdist_eq]
      exact le_add_of_nonneg_left hη.le
  have hρdistIntP :
      Integrable (fun x ↦ dist x (ρ x).1) (P : Measure E) := by
    -- Proof comment: the quantization error is dominated by the integrable anchor distance plus
    -- the constant budget `η`.
    refine Integrable.mono' ((integrable_const η).add hP) hρdist_meas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      calc
        ‖dist x (ρ x).1‖ = dist x (ρ x).1 := by
          simpa [Real.norm_eq_abs] using abs_of_nonneg (dist_nonneg : 0 ≤ dist x (ρ x).1)
        _ ≤ η + dist x x₀ := hρdist_le x
  have hρdistIntQ :
      Integrable (fun x ↦ dist x (ρ x).1) (Q : Measure E) := by
    refine Integrable.mono' ((integrable_const η).add hQ) hρdist_meas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      calc
        ‖dist x (ρ x).1‖ = dist x (ρ x).1 := by
          simpa [Real.norm_eq_abs] using abs_of_nonneg (dist_nonneg : 0 ≤ dist x (ρ x).1)
        _ ≤ η + dist x x₀ := hρdist_le x
  have hinsideP :
      ∫ x in K, dist x (ρ x).1 ∂(P : Measure E) ≤ η := by
    -- Proof comment: on the compact core, the representative map stays within the uniform
    -- `η`-net radius.
    have hmono :
        ∫ x, K.indicator (fun x ↦ dist x (ρ x).1) x ∂(P : Measure E) ≤
          ∫ x, η ∂(P : Measure E) := by
      refine MeasureTheory.integral_mono_ae (hρdistIntP.indicator hKcompact.measurableSet)
        (integrable_const η) ?_
      exact Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K
        · have happrox : dist x (ρ x).1 < η := by
            simpa [ρ, dist_comm] using hρbase_approx x hx
          have happrox' : dist x (ρ x).1 ≤ η := le_of_lt happrox
          simp [hx, happrox']
        · simp [hx, hη.le]
    calc
      ∫ x in K, dist x (ρ x).1 ∂(P : Measure E) =
          ∫ x, K.indicator (fun x ↦ dist x (ρ x).1) x ∂(P : Measure E) := by
        rw [MeasureTheory.integral_indicator hKcompact.measurableSet]
      _ ≤ ∫ x, η ∂(P : Measure E) := hmono
      _ = η := by
        rw [MeasureTheory.integral_const]
        simp [probReal_univ]
  have hinsideQ :
      ∫ x in K, dist x (ρ x).1 ∂(Q : Measure E) ≤ η := by
    -- Proof comment: the same uniform core bound holds under `Q`.
    have hmono :
        ∫ x, K.indicator (fun x ↦ dist x (ρ x).1) x ∂(Q : Measure E) ≤
          ∫ x, η ∂(Q : Measure E) := by
      refine MeasureTheory.integral_mono_ae (hρdistIntQ.indicator hKcompact.measurableSet)
        (integrable_const η) ?_
      exact Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K
        · have happrox : dist x (ρ x).1 < η := by
            simpa [ρ, dist_comm] using hρbase_approx x hx
          have happrox' : dist x (ρ x).1 ≤ η := le_of_lt happrox
          simp [hx, happrox']
        · simp [hx, hη.le]
    calc
      ∫ x in K, dist x (ρ x).1 ∂(Q : Measure E) =
          ∫ x, K.indicator (fun x ↦ dist x (ρ x).1) x ∂(Q : Measure E) := by
        rw [MeasureTheory.integral_indicator hKcompact.measurableSet]
      _ ≤ ∫ x, η ∂(Q : Measure E) := hmono
      _ = η := by
        rw [MeasureTheory.integral_const]
        simp [probReal_univ]
  have houtsideP :
      ∫ x in Kᶜ, dist x (ρ x).1 ∂(P : Measure E) =
        ∫ x in Kᶜ, dist x x₀ ∂(P : Measure E) := by
    -- Proof comment: on the tail cell, the representative map is exactly the anchor.
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hKcompact.measurableSet.compl] with x hx
    have htail : ρbase x = x₀ := hρbase_tail x hx
    simp [ρ, htail, dist_comm]
  have houtsideQ :
      ∫ x in Kᶜ, dist x (ρ x).1 ∂(Q : Measure E) =
        ∫ x in Kᶜ, dist x x₀ ∂(Q : Measure E) := by
    -- Proof comment: the same tail identity holds under `Q` because the representative map is
    -- still the anchor on `Kᶜ`.
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hKcompact.measurableSet.compl] with x hx
    have htail : ρbase x = x₀ := hρbase_tail x hx
    simp [ρ, htail, dist_comm]
  have hsplitP :
      ∫ x, dist x (ρ x).1 ∂(P : Measure E) =
        ∫ x in K, dist x (ρ x).1 ∂(P : Measure E) +
          ∫ x in Kᶜ, dist x (ρ x).1 ∂(P : Measure E) := by
    simpa using (MeasureTheory.integral_add_compl hKcompact.measurableSet hρdistIntP).symm
  have hsplitQ :
      ∫ x, dist x (ρ x).1 ∂(Q : Measure E) =
        ∫ x in K, dist x (ρ x).1 ∂(Q : Measure E) +
          ∫ x in Kᶜ, dist x (ρ x).1 ∂(Q : Measure E) := by
    simpa using (MeasureTheory.integral_add_compl hKcompact.measurableSet hρdistIntQ).symm
  have hmeanP :
      ∫ x, dist x (ρ x).1 ∂(P : Measure E) < ε := by
    rw [hsplitP, houtsideP]
    have hsum_lt :
        ∫ x in K, dist x (ρ x).1 ∂(P : Measure E) +
            ∫ x in Kᶜ, dist x x₀ ∂(P : Measure E) <
          η + η := by
      exact add_lt_add_of_le_of_lt hinsideP hPtail
    have hηeq : η + η = ε := by
      dsimp [η]
      ring
    calc
      ∫ x in K, dist x (ρ x).1 ∂(P : Measure E) +
          ∫ x in Kᶜ, dist x x₀ ∂(P : Measure E) <
        η + η := hsum_lt
      _ = ε := hηeq
  have hmeanQ :
      ∫ x, dist x (ρ x).1 ∂(Q : Measure E) < ε := by
    rw [hsplitQ, houtsideQ]
    have hsum_lt :
        ∫ x in K, dist x (ρ x).1 ∂(Q : Measure E) +
            ∫ x in Kᶜ, dist x x₀ ∂(Q : Measure E) <
          η + η := by
      exact add_lt_add_of_le_of_lt hinsideQ hQtail
    have hηeq : η + η = ε := by
      dsimp [η]
      ring
    calc
      ∫ x in K, dist x (ρ x).1 ∂(Q : Measure E) +
          ∫ x in Kᶜ, dist x x₀ ∂(Q : Measure E) <
        η + η := hsum_lt
      _ = ε := hηeq
  exact ⟨t, htfin, hx₀t, ρ, hρmeas, hρx₀, hmeanP, hmeanQ⟩

/-- A finite-range representative map preserves first-moment
integrability of the distance to the chosen representative. -/
private theorem integrable_dist_mapRepresentative_of_integrableDist
    (x₀ : E) {μ : ProbabilityMeasure E} {t : Set E} (htfin : t.Finite) {ρ : E → t}
    (hρmeas : Measurable ρ)
    (hμ : Integrable (fun x ↦ dist x x₀) (μ : Measure E)) :
    Integrable (fun x ↦ dist x (ρ x).1) (μ : Measure E) := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let C : ℝ := ∑ a : t, dist a.1 x₀
  have hC_nonneg : 0 ≤ C := by
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hrep_le : ∀ x, dist x₀ (ρ x).1 ≤ C := by
    intro x
    have hsingle :
        dist (ρ x).1 x₀ ≤ ∑ a : t, dist a.1 x₀ := by
      exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (ρ x))
    simpa [C, dist_comm] using hsingle
  have hbound : ∀ x, dist x (ρ x).1 ≤ dist x x₀ + C := by
    intro x
    calc
      dist x (ρ x).1 ≤ dist x x₀ + dist x₀ (ρ x).1 := dist_triangle _ _ _
      _ ≤ dist x x₀ + C := add_le_add_right (hrep_le x) _
  have hmeas : Measurable fun x ↦ dist x (ρ x).1 := by
    fun_prop
  -- Proof comment: a finite-range representative map contributes only a uniform additive error,
  -- so the anchored first moment of `μ` still dominates the new distance function.
  refine Integrable.mono' (hμ.add (integrable_const C)) hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    have hleft_nonneg : 0 ≤ dist x (ρ x).1 := dist_nonneg
    have hright_nonneg : 0 ≤ dist x x₀ + C := add_nonneg dist_nonneg hC_nonneg
    simpa [Real.norm_eq_abs, abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] using
      hbound x

/-- Inside the fiber of `a`, the preimage of a set `s` containing `a`
is the whole fiber. -/
private theorem preimage_inter_fiber_eq_fiber_of_mem
    {t : Set E} {ρ : E → t} {a : t} {s : Set t} (hsa : a ∈ s) :
    ρ ⁻¹' s ∩ ρ ⁻¹' {a} = ρ ⁻¹' {a} := by
  -- Proof comment: every point in the fiber already maps to `a`, so membership in `s` is
  -- automatic once `a ∈ s`.
  ext x
  constructor
  · intro hx
    exact hx.2
  · intro hx
    have hxEq : ρ x = a := by
      simpa using hx
    refine ⟨?_, hx⟩
    simpa [hxEq] using hsa

/-- If `a ∉ s`, then the preimage of `s` is disjoint from the fiber of
`a`. -/
private theorem preimage_inter_fiber_eq_empty_of_notMem
    {t : Set E} {ρ : E → t} {a : t} {s : Set t} (hsa : a ∉ s) :
    ρ ⁻¹' s ∩ ρ ⁻¹' {a} = (∅ : Set E) := by
  -- Proof comment: a point cannot simultaneously map to `a` and to a set excluding `a`.
  ext x
  constructor
  · intro hx
    have hxEq : ρ x = a := by
      simpa using hx.2
    have ha_mem : a ∈ s := by
      simpa [hxEq] using hx.1
    exact (hsa ha_mem).elim
  · intro hx
    simp at hx

/-- Pushing the restriction of `μ` to the fiber `ρ ⁻¹' {a}` forward
along `ρ` gives the scalar Dirac mass at `a` weighted by the fiber mass. -/
private theorem measure_map_restrict_fiber_eq_smul_dirac
    (μ : ProbabilityMeasure E) {t : Set E} {ρ : E → t} (hρmeas : Measurable ρ) (a : t) :
    Measure.map ρ ((μ : Measure E).restrict (ρ ⁻¹' {a})) =
      ((μ : Measure E) (ρ ⁻¹' {a})) • Measure.dirac a := by
  ext s hs
  by_cases hsa : a ∈ s
  · -- Proof comment: on a measurable set containing `a`, intersecting with the fiber leaves the
    -- full fiber, so the pushforward mass is exactly the fiber mass.
    rw [Measure.map_apply hρmeas hs, Measure.restrict_apply (hρmeas hs)]
    rw [preimage_inter_fiber_eq_fiber_of_mem hsa]
    simp [hsa]
  · -- Proof comment: if `a ∉ s`, the preimage of `s` misses the fiber completely, so both sides
    -- are zero.
    rw [Measure.map_apply hρmeas hs, Measure.restrict_apply (hρmeas hs)]
    rw [preimage_inter_fiber_eq_empty_of_notMem hsa]
    simp [hsa]

/-- The lifted finite-cell coupling transport cost is bounded by the
finite representative-space cost plus the two mean representative errors. -/
private theorem liftedMapCoupling_cost_le
    [hE : Nonempty E] {t : Set E} [Fintype t]
    (P Q : ProbabilityMeasure E) {ρ : E → t} (hρmeas : Measurable ρ)
    {ν : ProbabilityMeasure (t × t)}
    (hν : IsCoupling ν (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable))
    (hPρ : Integrable (fun x ↦ dist x (ρ x).1) (P : Measure E))
    (hQρ : Integrable (fun x ↦ dist x (ρ x).1) (Q : Measure E)) :
    ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2) ∂liftedMapCoupling P Q ρ ν ≤
      ∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) +
        ENNReal.ofReal
          (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
            ∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
  let μ : Measure (E × E) := liftedMapCoupling P Q ρ ν
  let errFst : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dist z.1 (ρ z.1).1)
  let coreCost : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dist (ρ z.1).1 (ρ z.2).1)
  let errSnd : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (dist z.2 (ρ z.2).1)
  have herrFst_meas : Measurable errFst := by
    -- Proof comment: the first quantization error is measurable because `ρ` is measurable.
    fun_prop
  have hcoreCost_meas : Measurable coreCost := by
    -- Proof comment: the representative-pair transport cost is a measurable pullback from `t × t`.
    fun_prop
  have herrSnd_meas : Measurable errSnd := by
    -- Proof comment: the second quantization error is the symmetric measurable companion.
    fun_prop
  have hpair_meas : Measurable (fun z : E × E ↦ (ρ z.1, ρ z.2)) := by
    fun_prop
  have hρcost_meas : Measurable (fun x : E ↦ ENNReal.ofReal (dist x (ρ x).1)) := by
    -- Proof comment: the one-coordinate representative error is measurable on `E`.
    fun_prop
  have hrepCost_meas : Measurable (fun ab : t × t ↦ ENNReal.ofReal (dist ab.1.1 ab.2.1)) := by
    -- Proof comment: the finite representative transport cost is measurable on `t × t`.
    fun_prop
  have hpointwise :
      ∀ z : E × E,
        ENNReal.ofReal (dist z.1 z.2) ≤ errFst z + coreCost z + errSnd z := by
    intro z
    have htri :
        dist z.1 z.2 ≤
          dist z.1 (ρ z.1).1 + dist (ρ z.1).1 (ρ z.2).1 + dist z.2 (ρ z.2).1 := by
      calc
        dist z.1 z.2 ≤ dist z.1 (ρ z.1).1 + dist (ρ z.1).1 z.2 := dist_triangle _ _ _
        _ ≤ dist z.1 (ρ z.1).1 +
              (dist (ρ z.1).1 (ρ z.2).1 + dist (ρ z.2).1 z.2) := by
            gcongr
            exact dist_triangle _ _ _
        _ = dist z.1 (ρ z.1).1 + dist (ρ z.1).1 (ρ z.2).1 + dist z.2 (ρ z.2).1 := by
            rw [dist_comm z.2 (ρ z.2).1, add_assoc]
    calc
      ENNReal.ofReal (dist z.1 z.2) ≤
          ENNReal.ofReal
            (dist z.1 (ρ z.1).1 + dist (ρ z.1).1 (ρ z.2).1 + dist z.2 (ρ z.2).1) :=
        ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal (dist z.1 (ρ z.1).1 + dist (ρ z.1).1 (ρ z.2).1) +
            ENNReal.ofReal (dist z.2 (ρ z.2).1) := by
          rw [ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
      _ = (ENNReal.ofReal (dist z.1 (ρ z.1).1) +
            ENNReal.ofReal (dist (ρ z.1).1 (ρ z.2).1)) +
            ENNReal.ofReal (dist z.2 (ρ z.2).1) := by
          rw [ENNReal.ofReal_add dist_nonneg dist_nonneg]
      _ = errFst z + coreCost z + errSnd z := by
          simp [errFst, coreCost, errSnd, add_assoc]
  have hErrFst :
      ∫⁻ z : E × E, errFst z ∂μ =
        ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(P : Measure E)) := by
    -- Proof comment: push the first error term through `Prod.fst`, then rewrite by the first
    -- marginal identity of the lifted coupling.
    calc
      ∫⁻ z : E × E, errFst z ∂μ =
          ∫⁻ x, ENNReal.ofReal (dist x (ρ x).1) ∂Measure.map Prod.fst μ := by
        simpa [μ, errFst] using
          (MeasureTheory.lintegral_map'
            (μ := μ) (f := fun x ↦ ENNReal.ofReal (dist x (ρ x).1)) (g := Prod.fst)
            hρcost_meas.aemeasurable measurable_fst.aemeasurable).symm
      _ = ∫⁻ x, ENNReal.ofReal (dist x (ρ x).1) ∂(P : Measure E) := by
        rw [liftedMapCoupling_fst_eq (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) hν]
      _ = ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(P : Measure E)) := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hPρ]
        exact Filter.Eventually.of_forall fun _ ↦ dist_nonneg
  have hCoreCost :
      ∫⁻ z : E × E, coreCost z ∂μ =
        ∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) := by
    -- Proof comment: pushing the lifted coupling forward by the pair of representatives recovers
    -- the finite coupling `ν`, so the core transport term becomes the finite-space cost.
    calc
      ∫⁻ z : E × E, coreCost z ∂μ =
          ∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂Measure.map
            (fun z : E × E ↦ (ρ z.1, ρ z.2)) μ := by
        simpa [μ, coreCost] using
          (MeasureTheory.lintegral_map'
            (μ := μ) (f := fun ab : t × t ↦ ENNReal.ofReal (dist ab.1.1 ab.2.1))
            (g := fun z : E × E ↦ (ρ z.1, ρ z.2))
            hrepCost_meas.aemeasurable hpair_meas.aemeasurable).symm
      _ = ∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) := by
        rw [liftedMapCoupling_map_representatives_eq
          (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) hν]
  have hErrSnd :
      ∫⁻ z : E × E, errSnd z ∂μ =
        ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
    -- Proof comment: the second error term is the same pushforward rewrite through `Prod.snd`.
    calc
      ∫⁻ z : E × E, errSnd z ∂μ =
          ∫⁻ x, ENNReal.ofReal (dist x (ρ x).1) ∂Measure.map Prod.snd μ := by
        simpa [μ, errSnd] using
          (MeasureTheory.lintegral_map'
            (μ := μ) (f := fun x ↦ ENNReal.ofReal (dist x (ρ x).1)) (g := Prod.snd)
            hρcost_meas.aemeasurable measurable_snd.aemeasurable).symm
      _ = ∫⁻ x, ENNReal.ofReal (dist x (ρ x).1) ∂(Q : Measure E) := by
        rw [liftedMapCoupling_snd_eq (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) hν]
      _ = ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hQρ]
        exact Filter.Eventually.of_forall fun _ ↦ dist_nonneg
  have hIntP_nonneg : 0 ≤ ∫ x, dist x (ρ x).1 ∂(P : Measure E) := by
    exact MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg
  have hIntQ_nonneg : 0 ≤ ∫ x, dist x (ρ x).1 ∂(Q : Measure E) := by
    exact MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg
  calc
    ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2) ∂μ ≤
        ∫⁻ z : E × E, errFst z + coreCost z + errSnd z ∂μ := by
      exact lintegral_mono hpointwise
    _ = (∫⁻ z : E × E, errFst z ∂μ + ∫⁻ z : E × E, coreCost z ∂μ) +
          ∫⁻ z : E × E, errSnd z ∂μ := by
      rw [show (fun z : E × E ↦ errFst z + coreCost z + errSnd z) =
          fun z : E × E ↦ (errFst z + coreCost z) + errSnd z by
            funext z; simp [add_assoc]]
      rw [MeasureTheory.lintegral_add_right'
          (f := fun z : E × E ↦ errFst z + coreCost z)
          (g := errSnd) herrSnd_meas.aemeasurable]
      rw [MeasureTheory.lintegral_add_left' (f := errFst) (g := coreCost)
          herrFst_meas.aemeasurable]
    _ = (∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) +
          ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(P : Measure E))) +
          ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
      rw [hErrFst, hCoreCost, hErrSnd]
      simp [add_assoc, add_left_comm, add_comm]
    _ = ∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) +
          ENNReal.ofReal
            (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
              ∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
      rw [show
          (∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) +
              ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(P : Measure E))) +
              ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(Q : Measure E)) =
            ∫⁻ ab : t × t, ENNReal.ofReal (dist ab.1.1 ab.2.1) ∂(ν : Measure (t × t)) +
              (ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(P : Measure E)) +
                ENNReal.ofReal (∫ x, dist x (ρ x).1 ∂(Q : Measure E))) by
            simp [add_assoc]]
      rw [← ENNReal.ofReal_add hIntP_nonneg hIntQ_nonneg]

/-- For laws with finite first moment at the anchor, the Wasserstein distance is at most that of
their pushforwards by a measurable finite representative map plus the sum of the two mean
displacements. -/
public theorem wassersteinDistance_le_mapRepresentative_addError
    (x₀ : E) {P Q : ProbabilityMeasure E} {t : Set E} (htfin : t.Finite) {ρ : E → t}
    (hρmeas : Measurable ρ)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E)) :
    wassersteinDistance P Q ≤
      wassersteinDistance (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable) +
        ENNReal.ofReal
          (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
            ∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
  classical
  -- Local instance justification (proof-local temporary data): the finite enumeration of this subtype requires a Fintype built from htfin.
  letI : Fintype t := htfin.fintype
  let Pρ : ProbabilityMeasure t := P.map (f := ρ) hρmeas.aemeasurable
  let Qρ : ProbabilityMeasure t := Q.map (f := ρ) hρmeas.aemeasurable
  let err :
      ℝ≥0∞ :=
    ENNReal.ofReal
      (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
        ∫ x, dist x (ρ x).1 ∂(Q : Measure E))
  have hPρ :
      Integrable (fun x ↦ dist x (ρ x).1) (P : Measure E) :=
    integrable_dist_mapRepresentative_of_integrableDist
      (x₀ := x₀) (μ := P) (htfin := htfin) (ρ := ρ) hρmeas hP
  have hQρ :
      Integrable (fun x ↦ dist x (ρ x).1) (Q : Measure E) :=
    integrable_dist_mapRepresentative_of_integrableDist
      (x₀ := x₀) (μ := Q) (htfin := htfin) (ρ := ρ) hρmeas hQ
  let S : Set ℝ≥0∞ :=
    Set.range fun π : Coupling Pρ Qρ ↦
      ∫⁻ z : t × t, ENNReal.ofReal (dist z.1.1 z.2.1)
        ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))
  have hcompare :
      ∀ π : Coupling Pρ Qρ, wassersteinDistance P Q ≤
        (∫⁻ z : t × t, ENNReal.ofReal (dist z.1.1 z.2.1)
          ∂((π.1 : ProbabilityMeasure (t × t)) : Measure (t × t))) + err := by
    intro π
    let πlift : ProbabilityMeasure (E × E) :=
      { val := liftedMapCoupling (hE := ⟨x₀⟩) P Q ρ π.1
        property := by
        -- Proof comment: the first marginal already has total mass one, so every lifted finite
        -- coupling is automatically a probability measure on `E × E`.
          have hmass :
              (liftedMapCoupling (hE := ⟨x₀⟩) P Q ρ π.1) Set.univ = 1 := by
            calc
              (liftedMapCoupling (hE := ⟨x₀⟩) P Q ρ π.1) Set.univ =
                  (Measure.map Prod.fst (liftedMapCoupling (hE := ⟨x₀⟩) P Q ρ π.1)) Set.univ := by
                rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
              _ = (P : Measure E) Set.univ := by
                rw [liftedMapCoupling_fst_eq
                  (hE := ⟨x₀⟩) (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) π.2]
              _ = 1 := by simp
          exact IsProbabilityMeasure.mk hmass }
    have hπlift : IsCoupling πlift P Q := by
      constructor
      · -- Proof comment: the lifted measure has first marginal `P` by construction.
        simpa [πlift, Measure.fst] using
          liftedMapCoupling_fst_eq (hE := ⟨x₀⟩) (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) π.2
      · -- Proof comment: the second marginal identity is the symmetric companion.
        simpa [πlift, Measure.snd] using
          liftedMapCoupling_snd_eq (hE := ⟨x₀⟩) (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) π.2
    have hambient :
        wassersteinDistance P Q ≤
          ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2) ∂(πlift : Measure (E × E)) := by
      -- Proof comment: the defining infimum is bounded above by the cost of any admissible
      -- ambient coupling, so we use the lift of `π`.
      rw [wassersteinDistance]
      exact sInf_le ⟨⟨πlift, hπlift⟩, rfl⟩
    exact le_trans hambient (by
      simpa [πlift, err] using
        liftedMapCoupling_cost_le
          (hE := ⟨x₀⟩) (P := P) (Q := Q) (ρ := ρ) (hρmeas := hρmeas) π.2 hPρ hQρ)
  calc
    wassersteinDistance P Q ≤ ⨅ r ∈ S, r + err := by
      refine le_iInf ?_
      intro r
      refine le_iInf ?_
      intro hr
      rcases hr with ⟨π, rfl⟩
      exact hcompare π
    _ = wassersteinDistance Pρ Qρ + err := by
      change (⨅ r ∈ S, r + err) = sInf S + err
      exact (ENNReal.sInf_add (s := S) (a := err)).symm
    _ = wassersteinDistance (P.map (f := ρ) hρmeas.aemeasurable) (Q.map (f := ρ) hρmeas.aemeasurable) +
        ENNReal.ofReal
          (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
            ∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
      rfl

/-- A finite-subtype dual witness transports back to the ambient space
with only the mean quantization error loss. -/
public theorem mapRepresentativeDual_le_dual_addError
    (x₀ : E) {P Q : ProbabilityMeasure E} {t : Set E} (htfin : t.Finite) (hx₀t : x₀ ∈ t)
    {ρ : E → t} (hρmeas : Measurable ρ) (hρx₀ : ρ x₀ = ⟨x₀, hx₀t⟩)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E)) :
    ENNReal.ofReal
        (sSup {r : ℝ | ∃ g : t → ℝ,
          g ⟨x₀, hx₀t⟩ = 0 ∧
            LipschitzWith 1 g ∧
            r = ∫ x, g x ∂((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) -
              ∫ x, g x ∂((Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t)}) ≤
      ENNReal.ofReal
          (sSup {r : ℝ | ∃ f : E → ℝ,
            f x₀ = 0 ∧
              LipschitzWith 1 f ∧
              r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}) +
        ENNReal.ofReal
          (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
            ∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
  classical
  -- Local instance justification (proof-local temporary data): finite-type integrability uses the Finite instance from htfin.
  letI : Finite t := htfin.to_subtype
  let finiteDualSet : Set ℝ :=
    {r : ℝ | ∃ g : t → ℝ,
      g ⟨x₀, hx₀t⟩ = 0 ∧
        LipschitzWith 1 g ∧
        r = ∫ x, g x ∂((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) -
          ∫ x, g x ∂((Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t)}
  let ambientDualSet : Set ℝ :=
    {r : ℝ | ∃ f : E → ℝ,
      f x₀ = 0 ∧
        LipschitzWith 1 f ∧
        r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}
  let errReal : ℝ :=
    ∫ x, dist x (ρ x).1 ∂(P : Measure E) +
      ∫ x, dist x (ρ x).1 ∂(Q : Measure E)
  have hfinite_nonempty : finiteDualSet.Nonempty := by
    exact ⟨0, fun _ ↦ 0, rfl, LipschitzWith.const' (K := 1) 0, by simp⟩
  have hfinite_bdd : BddAbove finiteDualSet := by
    refine ⟨(∫⁻ z : t × t, ENNReal.ofReal (dist z.1.1 z.2.1)
      ∂(((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t).prod
        (Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) :
          ProbabilityMeasure (t × t)) : Measure (t × t))).toReal, ?_⟩
    intro r hr
    rcases hr with ⟨g, hg₀, hgLip, rfl⟩
    -- Proof comment: weak duality on the finite representative space bounds every finite witness
    -- by the cost of the product coupling of the representative laws.
    exact lipschitzIntegralDifference_le_couplingCost
      (x₀ := ⟨x₀, hx₀t⟩)
      (P := P.map (f := ρ) hρmeas.aemeasurable)
      (Q := Q.map (f := ρ) hρmeas.aemeasurable)
      (π := (P.map (f := ρ) hρmeas.aemeasurable).prod (Q.map (f := ρ) hρmeas.aemeasurable))
      (isCoupling_prod _ _) hg₀ hgLip
      MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
  have hambient_nonempty : ambientDualSet.Nonempty := by
    refine ⟨0, ?_⟩
    exact ⟨fun _ ↦ 0, by simp, LipschitzWith.const' (K := 1) 0, by simp⟩
  have hambient_bdd : BddAbove ambientDualSet := by
    refine ⟨(∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
      ∂((P.prod Q : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal, ?_⟩
    intro r hr
    rcases hr with ⟨f, hf₀, hfLip, rfl⟩
    -- Proof comment: the ambient product coupling gives the same weak-duality upper bound for
    -- every anchored ambient witness.
    exact lipschitzIntegralDifference_le_couplingCost
      (x₀ := x₀) (P := P) (Q := Q) (π := P.prod Q) (isCoupling_prod P Q)
      hf₀ hfLip hP hQ
  have hambient_nonneg : 0 ≤ sSup ambientDualSet := by
    exact le_csSup hambient_bdd (by
      exact ⟨fun _ ↦ 0, by simp, LipschitzWith.const' (K := 1) 0, by simp⟩)
  have hErrNonneg : 0 ≤ errReal := by
    dsimp [errReal]
    have hPnonneg : 0 ≤ ∫ x, dist x (ρ x).1 ∂(P : Measure E) := by
      exact MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg
    have hQnonneg : 0 ≤ ∫ x, dist x (ρ x).1 ∂(Q : Measure E) := by
      exact MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg
    linarith
  have hupper :
      ∀ r ∈ finiteDualSet, r ≤ sSup ambientDualSet + errReal := by
    intro r hr
    rcases hr with ⟨g, hg₀, hgLip, rfl⟩
    let gOnE : E → ℝ := fun x ↦ if hx : x ∈ t then g ⟨x, hx⟩ else 0
    have hgOnELip : LipschitzOnWith 1 gOnE t := by
      intro x hx y hy
      -- Proof comment: on the representative subset, the auxiliary total-space spelling of `g`
      -- agrees with the original finite witness, so the same Lipschitz bound applies.
      simpa [gOnE, hx, hy] using hgLip ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨f, hfLip, hfEq⟩ := hgOnELip.extend_real
    have hEqAtRepresentative : ∀ x, f (ρ x).1 = g (ρ x) := by
      intro x
      calc
        f (ρ x).1 = gOnE (ρ x).1 := (hfEq (ρ x).2).symm
        _ = g (ρ x) := by simp [gOnE, (ρ x).2]
    have hf₀ : f x₀ = 0 := by
      -- Proof comment: the extension still agrees with the finite witness at the distinguished
      -- representative of the anchor.
      calc
        f x₀ = g (ρ x₀) := by simpa [hρx₀] using hEqAtRepresentative x₀
        _ = g ⟨x₀, hx₀t⟩ := by rw [hρx₀]
        _ = 0 := hg₀
    have hfIntP : Integrable f (P : Measure E) :=
      anchoredLipschitz_integrable_of_integrableDist x₀ P hf₀ hfLip hP
    have hfIntQ : Integrable f (Q : Measure E) :=
      anchoredLipschitz_integrable_of_integrableDist x₀ Q hf₀ hfLip hQ
    have hgIntPρ :
        Integrable g ((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) :=
      MeasureTheory.Integrable.of_finite
    have hgIntQρ :
        Integrable g ((Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) :=
      MeasureTheory.Integrable.of_finite
    have hgRhoIntP : Integrable (fun x ↦ g (ρ x)) (P : Measure E) :=
      hgIntPρ.comp_measurable hρmeas
    have hgRhoIntQ : Integrable (fun x ↦ g (ρ x)) (Q : Measure E) :=
      hgIntQρ.comp_measurable hρmeas
    have hErrIntP :
        Integrable (fun x ↦ dist x (ρ x).1) (P : Measure E) :=
      integrable_dist_mapRepresentative_of_integrableDist
        (x₀ := x₀) (μ := P) (htfin := htfin) (ρ := ρ) hρmeas hP
    have hErrIntQ :
        Integrable (fun x ↦ dist x (ρ x).1) (Q : Measure E) :=
      integrable_dist_mapRepresentative_of_integrableDist
        (x₀ := x₀) (μ := Q) (htfin := htfin) (ρ := ρ) hρmeas hQ
    have hRepP :
        ∫ x, g x ∂((P.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) =
          ∫ x, g (ρ x) ∂(P : Measure E) := by
      -- Proof comment: representative expectations are just ambient expectations of the pulled-back
      -- finite witness along the measurable representative map.
      simpa using
        (MeasureTheory.integral_map (μ := (P : Measure E)) hρmeas.aemeasurable
          hgIntPρ.aestronglyMeasurable)
    have hRepQ :
        ∫ x, g x ∂((Q.map (f := ρ) hρmeas.aemeasurable : ProbabilityMeasure t) : Measure t) =
          ∫ x, g (ρ x) ∂(Q : Measure E) := by
      -- Proof comment: the same pushforward identity rewrites the representative expectation
      -- under `Q`.
      simpa using
        (MeasureTheory.integral_map (μ := (Q : Measure E)) hρmeas.aemeasurable
          hgIntQρ.aestronglyMeasurable)
    have hPointwise :
        ∀ x, ‖f x - g (ρ x)‖ ≤ dist x (ρ x).1 := by
      intro x
      -- Proof comment: the extension is globally `1`-Lipschitz and agrees with the finite witness
      -- at each representative point.
      simpa [Real.dist_eq, hEqAtRepresentative x] using hfLip.dist_le_mul x (ρ x).1
    have hPcompare :
        ∫ x, g (ρ x) ∂(P : Measure E) ≤
          ∫ x, f x ∂(P : Measure E) + ∫ x, dist x (ρ x).1 ∂(P : Measure E) := by
      have hmono :
          ∫ x, g (ρ x) ∂(P : Measure E) ≤
            ∫ x, (f x + dist x (ρ x).1) ∂(P : Measure E) := by
        refine MeasureTheory.integral_mono hgRhoIntP (hfIntP.add hErrIntP) ?_
        intro x
        have hx := hPointwise x
        have hx' := abs_le.mp (by simpa [Real.norm_eq_abs] using hx)
        linarith
      simpa [MeasureTheory.integral_add hfIntP hErrIntP] using hmono
    have hQcompare :
        ∫ x, f x ∂(Q : Measure E) ≤
          ∫ x, g (ρ x) ∂(Q : Measure E) + ∫ x, dist x (ρ x).1 ∂(Q : Measure E) := by
      have hmono :
          ∫ x, f x ∂(Q : Measure E) ≤
            ∫ x, (g (ρ x) + dist x (ρ x).1) ∂(Q : Measure E) := by
        refine MeasureTheory.integral_mono hfIntQ (hgRhoIntQ.add hErrIntQ) ?_
        intro x
        have hx := hPointwise x
        have hx' := abs_le.mp (by simpa [Real.norm_eq_abs] using hx)
        linarith
      simpa [MeasureTheory.integral_add hgRhoIntQ hErrIntQ] using hmono
    have hambient_mem :
        ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) ∈ ambientDualSet := by
      exact ⟨f, hf₀, hfLip, rfl⟩
    have hambient_le :
        ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) ≤ sSup ambientDualSet := by
      exact le_csSup hambient_bdd hambient_mem
    -- Proof comment: after rewriting the representative expectations through `ρ`, the two
    -- pointwise extension bounds control the loss by the mean quantization error.
    rw [hRepP, hRepQ]
    linarith
  have hmain :
      sSup finiteDualSet ≤ sSup ambientDualSet + errReal := by
    exact csSup_le hfinite_nonempty hupper
  calc
    ENNReal.ofReal (sSup finiteDualSet) ≤ ENNReal.ofReal (sSup ambientDualSet + errReal) := by
      exact ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (sSup ambientDualSet) + ENNReal.ofReal errReal := by
      rw [ENNReal.ofReal_add hambient_nonneg hErrNonneg]
    _ =
        ENNReal.ofReal
          (sSup {r : ℝ | ∃ f : E → ℝ,
            f x₀ = 0 ∧
              LipschitzWith 1 f ∧
              r = ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E)}) +
          ENNReal.ofReal
            (∫ x, dist x (ρ x).1 ∂(P : Measure E) +
              ∫ x, dist x (ρ x).1 ∂(Q : Measure E)) := by
      simp [ambientDualSet, errReal]

end ProbabilityTheory
