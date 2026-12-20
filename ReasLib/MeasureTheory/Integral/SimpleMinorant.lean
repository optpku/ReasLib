/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lower integrals as suprema of simple minorants

Integrating a finite sum of weighted indicators of measurable subsets
gives the sum of the coefficients times the corresponding set measures.
For an extended nonnegative function on a null-measurable set, its
restricted lower integral is the supremum over such simple functions
bounded by it pointwise on the set, provided the function is
almost everywhere measurable for the restricted measure.
-/

@[expose] public section

namespace MeasureTheory

/-- A function is simple on a set if it is a finite sum of finite nonnegative coefficients
times indicators of measurable subsets of that set. -/
def IsNNRealSimpleOn {X : Type*} [MeasurableSpace X] (Ω : Set X)
    (s : X → ENNReal) : Prop :=
  ∃ (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set X),
    (∀ k : Fin m, MeasurableSet (E k)) ∧
      (∀ k : Fin m, E k ⊆ Ω) ∧
      s = fun x =>
        ∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x

/-- The coefficient-measure sum of a finite family of sets weighted by nonnegative real coefficients. -/
noncomputable def weightedMeasureSum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set X) : ENNReal :=
  ∑ k : Fin m, (a k : ENNReal) * μ (E k)

/-- The integral of a finite sum of weighted measurable indicators equals the coefficient-measure sum
when every indicated set is contained in the integration set. -/
theorem setLIntegral_sum_mul_indicator {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    (Ω : Set X)
    (m : ℕ) (a : Fin m → NNReal) (E : Fin m → Set X)
    (hE_meas : ∀ k : Fin m, MeasurableSet (E k))
    (hE_sub : ∀ k : Fin m, E k ⊆ Ω) :
    (∫⁻ x in Ω,
        (∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x)
          ∂μ)
      = ∑ k : Fin m, (a k : ENNReal) * μ (E k) := by
  have hIndicatorIntegral :
      ∀ k : Fin m,
        (∫⁻ x in Ω, Set.indicator (E k) (fun _ => (1 : ENNReal)) x ∂μ) =
          μ (E k) := by
    intro k
    calc
      (∫⁻ x in Ω, Set.indicator (E k) (fun _ => (1 : ENNReal)) x ∂μ)
          = ∫⁻ x in E k ∩ Ω, (1 : ENNReal) ∂μ := by
              simpa using
                (MeasureTheory.setLIntegral_indicator (μ := μ)
                  (s := E k) (t := Ω) (f := fun _ : X => (1 : ENNReal)) (hE_meas k))
      _ = μ (E k ∩ Ω) := by
            simpa using
              (MeasureTheory.setLIntegral_one (μ := μ) (s := E k ∩ Ω))
      _ = μ (E k) := by
            rw [Set.inter_eq_left.mpr (hE_sub k)]
  have hScaledIntegral :
      ∀ k : Fin m,
        (∫⁻ x in Ω,
            (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x
              ∂μ) =
          (a k : ENNReal) * μ (E k) := by
    intro k
    calc
      (∫⁻ x in Ω,
          (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x
            ∂μ)
          = (a k : ENNReal) *
              (∫⁻ x in Ω, Set.indicator (E k) (fun _ => (1 : ENNReal)) x
                ∂μ) := by
                  simpa using!
                    (MeasureTheory.lintegral_const_mul (a k : ENNReal)
                      ((measurable_one.indicator (hE_meas k))))
      _ = (a k : ENNReal) * μ (E k) := by
            rw [hIndicatorIntegral k]
  have hSummandMeasurable :
      ∀ k : Fin m,
        Measurable
          (fun x : X =>
            (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x) := by
    intro k
    exact measurable_const.mul (measurable_one.indicator (hE_meas k))
  calc
    (∫⁻ x in Ω,
        (∑ k : Fin m, (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x)
          ∂μ)
        =
          ∑ k : Fin m,
            ∫⁻ x in Ω,
              (a k : ENNReal) * Set.indicator (E k) (fun _ => (1 : ENNReal)) x
                ∂μ := by
                  simpa using
                    (lintegral_finsetSum
                      (s := Finset.univ)
                      (f := fun k x =>
                        (a k : ENNReal) *
                          Set.indicator (E k) (fun _ => (1 : ENNReal)) x)
                      (μ := μ.restrict Ω)
                      (fun k hk => hSummandMeasurable k))
    _ = ∑ k : Fin m, (a k : ENNReal) * μ (E k) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          exact hScaledIntegral k

/-- The supremum of integrals of supported finite nonnegative simple functions
that are pointwise bounded by a given function on the integration set. -/
noncomputable def simpleMinorantLIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    (Ω : Set X) (f : X → ENNReal) : ENNReal :=
  ⨆ (s : X → ENNReal) (_hs : IsNNRealSimpleOn Ω s)
      (_hdom : ∀ x ∈ Ω, s x ≤ f x), ∫⁻ x in Ω, s x ∂μ

/-- A simple function supported on a set vanishes at every point outside that set. -/
lemma IsNNRealSimpleOn.eq_zero_of_notMem {X : Type*} [MeasurableSpace X]
    {Ω : Set X} {s : X → ENNReal}
    (hs : IsNNRealSimpleOn Ω s) :
    ∀ x ∉ Ω, s x = 0 := by
  intro x hxΩ
  rcases hs with ⟨m, a, E, hE_meas, hE_sub, hs_repr⟩
  rw [hs_repr]
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hxE : x ∉ E k := by
    intro hxEk
    exact hxΩ (hE_sub k hxEk)
  simp [Set.indicator_of_notMem, hxE]

/-- The integral of a supported simple minorant is at most the integral of the function it minorizes. -/
lemma lintegral_le_of_nnrealSimpleOn_minorant {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    {Ω : Set X} {f s : X → ENNReal}
    (hs : IsNNRealSimpleOn Ω s)
    (hdom : ∀ x ∈ Ω, s x ≤ f x) :
    (∫⁻ x in Ω, s x ∂μ) ≤
      (∫⁻ x in Ω, f x ∂μ) := by
  refine MeasureTheory.lintegral_mono ?_
  intro x
  by_cases hx : x ∈ Ω
  · exact hdom x hx
  · have hsx : s x = 0 := IsNNRealSimpleOn.eq_zero_of_notMem hs x hx
    simpa [hsx] using (bot_le (f x))

/-- Restricting a nonnegative simple function to a measurable subset yields a supported
finite indicator representation after coercion to extended nonnegative reals. -/
lemma SimpleFunc.isNNRealSimpleOn_restrict {X : Type*} [MeasurableSpace X]
    {Ω t : Set X} (ht : MeasurableSet t) (htΩ : t ⊆ Ω)
    (φ : MeasureTheory.SimpleFunc X NNReal) :
    IsNNRealSimpleOn Ω
      (fun x => ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x) := by
  classical
  let m : ℕ := φ.range.card
  let e : Fin m ≃ φ.range := (Finset.equivFin φ.range).symm
  refine ⟨m, (fun k => (e k).1), (fun k => t ∩ (φ ⁻¹' {(e k).1})), ?_, ?_, ?_⟩
  · intro k
    exact ht.inter (φ.measurableSet_preimage _)
  · intro k
    intro x hx
    exact htΩ hx.1
  · funext x
    by_cases hx : x ∈ t
    · have hsum_reindex :
          (∑ k : Fin m,
            ((e k).1 : ENNReal) *
              Set.indicator (t ∩ φ ⁻¹' {(e k).1}) (fun _ => (1 : ENNReal)) x) =
            ∑ r : φ.range,
              (r.1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {r.1}) (fun _ => (1 : ENNReal)) x := by
          exact Fintype.sum_equiv e
            (fun k =>
              ((e k).1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {(e k).1}) (fun _ => (1 : ENNReal)) x)
            (fun r =>
              (r.1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {r.1}) (fun _ => (1 : ENNReal)) x)
            (by
              intro k
              rfl)
      have hsum_indicator :
          (∑ r : φ.range,
            (r.1 : ENNReal) *
              Set.indicator (t ∩ φ ⁻¹' {r.1}) (fun _ => (1 : ENNReal)) x) =
            ∑ r : φ.range, if φ x = r.1 then (r.1 : ENNReal) else 0 := by
          refine Fintype.sum_congr
            (fun r : φ.range =>
              (r.1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {r.1}) (fun _ => (1 : ENNReal)) x)
            (fun r : φ.range => if φ x = r.1 then (r.1 : ENNReal) else 0) ?_
          intro r
          by_cases hxr : φ x = r.1
          · have hxmem : x ∈ t ∩ φ ⁻¹' {r.1} := by
              exact ⟨hx, by simpa [Set.mem_preimage] using hxr⟩
            simp [Set.indicator_of_mem, hxmem, hxr]
          · have hxnmem : x ∉ t ∩ φ ⁻¹' {r.1} := by
              intro hxint
              exact hxr (by simpa [Set.mem_preimage] using hxint.2)
            simp [Set.indicator_of_notMem, hxnmem, hxr]
      have hsum_single :
          (∑ r : φ.range, if φ x = r.1 then (r.1 : ENNReal) else 0) = (φ x : ENNReal) := by
        let r0 : φ.range := ⟨φ x, φ.mem_range_self x⟩
        calc
          (∑ r : φ.range, if φ x = r.1 then (r.1 : ENNReal) else 0)
              = if φ x = r0.1 then (r0.1 : ENNReal) else 0 := by
                  exact Fintype.sum_eq_single r0 (by
                    intro r hr
                    by_cases hxr : φ x = r.1
                    · exfalso
                      apply hr
                      apply Subtype.ext
                      simpa [r0] using hxr.symm
                    · simp [hxr])
          _ = (φ x : ENNReal) := by
                simp [r0]
      calc
        ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x = (φ x : ENNReal) := by
          simp [MeasureTheory.SimpleFunc.map_apply, MeasureTheory.SimpleFunc.restrict_apply, ht, hx]
        _ = ∑ r : φ.range, if φ x = r.1 then (r.1 : ENNReal) else 0 := by
              symm
              exact hsum_single
        _ = ∑ r : φ.range,
              (r.1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {r.1}) (fun _ => (1 : ENNReal)) x := by
              symm
              exact hsum_indicator
        _ = ∑ k : Fin m,
              ((e k).1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {(e k).1}) (fun _ => (1 : ENNReal)) x := by
              symm
              exact hsum_reindex
    · calc
        ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x = 0 := by
          simp [MeasureTheory.SimpleFunc.map_apply, MeasureTheory.SimpleFunc.restrict_apply, ht, hx]
        _ = ∑ k : Fin m,
              ((e k).1 : ENNReal) *
                Set.indicator (t ∩ φ ⁻¹' {(e k).1}) (fun _ => (1 : ENNReal)) x := by
              symm
              simp [hx]

/-- For a null-measurable set and an almost everywhere measurable function on it,
the restricted lower integral equals the supremum of supported finite simple minorant integrals. -/
theorem setLIntegral_eq_simpleMinorantLIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X)
    (Ω : Set X) (f : X → ENNReal)
    (hΩ : MeasureTheory.NullMeasurableSet Ω μ)
    (hf : AEMeasurable f (μ.restrict Ω)) :
    (∫⁻ x in Ω, f x ∂μ) = simpleMinorantLIntegral μ Ω f := by
  classical
  rcases hΩ.exists_measurable_subset_ae_eq with ⟨t, ht_sub, ht_meas, ht_ae⟩
  have hrestrict : μ.restrict Ω = μ.restrict t := by
    simpa using (MeasureTheory.Measure.restrict_congr_set (μ := μ) ht_ae.symm)
  have h_sup_le : simpleMinorantLIntegral μ Ω f ≤ (∫⁻ x in Ω, f x ∂μ) := by
    unfold simpleMinorantLIntegral
    refine iSup_le ?_
    intro s
    refine iSup_le ?_
    intro hs
    refine iSup_le ?_
    intro hdom
    exact lintegral_le_of_nnrealSimpleOn_minorant μ (Ω := Ω) (f := f) hs hdom
  have h_integral_le_sup : (∫⁻ x in Ω, f x ∂μ) ≤ simpleMinorantLIntegral μ Ω f := by
    calc
      (∫⁻ x in Ω, f x ∂μ)
          = ⨆ (φ : MeasureTheory.SimpleFunc X NNReal)
              (_hφ : ∀ x, (φ x : ENNReal) ≤ f x),
              (φ.map ((↑) : NNReal → ENNReal)).lintegral (μ.restrict Ω) := by
                simpa using (MeasureTheory.lintegral_eq_nnreal f (μ.restrict Ω))
      _ ≤ simpleMinorantLIntegral μ Ω f := by
        refine iSup_le ?_
        intro φ
        refine iSup_le ?_
        intro hφ
        let sfun : X → ENNReal :=
          fun x => ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x
        have hs_simple : IsNNRealSimpleOn Ω sfun := by
          exact SimpleFunc.isNNRealSimpleOn_restrict
            (Ω := Ω) (t := t) ht_meas ht_sub φ
        have hs_dom : ∀ x ∈ Ω, sfun x ≤ f x := by
          intro x hxΩ
          by_cases hxt : x ∈ t
          · change ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x ≤ f x
            calc
              ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x = (φ x : ENNReal) := by
                simp [MeasureTheory.SimpleFunc.map_apply, MeasureTheory.SimpleFunc.restrict_apply,
                  ht_meas, hxt]
              _ ≤ f x := hφ x
          · change ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x ≤ f x
            have hsx : ((φ.restrict t).map ((↑) : NNReal → ENNReal)) x = 0 := by
              simp [MeasureTheory.SimpleFunc.map_apply, MeasureTheory.SimpleFunc.restrict_apply,
                ht_meas, hxt]
            simpa [hsx] using (show (0 : ENNReal) ≤ f x from bot_le)
        have hs_restrict_self :
            (((φ.restrict t).map ((↑) : NNReal → ENNReal)).restrict t) =
              ((φ.restrict t).map ((↑) : NNReal → ENNReal)) := by
          ext x
          by_cases hxt : x ∈ t
          · simp [MeasureTheory.SimpleFunc.restrict_apply, ht_meas, hxt]
          · simp [MeasureTheory.SimpleFunc.restrict_apply, ht_meas, hxt]
        have hterm_eq :
            (φ.map ((↑) : NNReal → ENNReal)).lintegral (μ.restrict Ω) =
              ∫⁻ x in Ω, sfun x ∂μ := by
          have h_to_t :
              (φ.map ((↑) : NNReal → ENNReal)).lintegral (μ.restrict Ω) =
                (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral μ := by
            calc
              (φ.map ((↑) : NNReal → ENNReal)).lintegral (μ.restrict Ω)
                  = (φ.map ((↑) : NNReal → ENNReal)).lintegral (μ.restrict t) := by
                      rw [hrestrict]
              _ = ((φ.map ((↑) : NNReal → ENNReal)).restrict t).lintegral μ := by
                    symm
                    exact MeasureTheory.SimpleFunc.restrict_lintegral_eq_lintegral_restrict
                      (μ := μ) (φ.map ((↑) : NNReal → ENNReal)) ht_meas
              _ = (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral μ := by
                    rw [← MeasureTheory.SimpleFunc.map_coe_ennreal_restrict]
          have h_from_t :
              (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral μ =
                (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral
                  (μ.restrict Ω) := by
            calc
              (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral μ
                  = ((((φ.restrict t).map ((↑) : NNReal → ENNReal)).restrict t)).lintegral
                      μ := by
                        simpa [hs_restrict_self]
              _ = (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral
                    (μ.restrict t) := by
                      exact MeasureTheory.SimpleFunc.restrict_lintegral_eq_lintegral_restrict
                        (μ := μ)
                        (((φ.restrict t).map ((↑) : NNReal → ENNReal))) ht_meas
              _ = (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral
                    (μ.restrict Ω) := by
                      rw [← hrestrict]
          calc
            (φ.map ((↑) : NNReal → ENNReal)).lintegral (μ.restrict Ω)
                = (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral μ :=
                  h_to_t
            _ = (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral
                  (μ.restrict Ω) :=
                  h_from_t
            _ = ∫⁻ x in Ω, sfun x ∂μ := by
                  change (((φ.restrict t).map ((↑) : NNReal → ENNReal))).lintegral
                      (μ.restrict Ω) =
                    ∫⁻ x, sfun x ∂(μ.restrict Ω)
                  symm
                  exact MeasureTheory.SimpleFunc.lintegral_eq_lintegral
                    (((φ.restrict t).map ((↑) : NNReal → ENNReal)))
                    (μ.restrict Ω)
        exact le_iSup_of_le sfun (le_iSup_of_le hs_simple (le_iSup_of_le hs_dom (le_of_eq hterm_eq)))
  exact le_antisymm h_integral_le_sup h_sup_le

end MeasureTheory
