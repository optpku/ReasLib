/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Thickening
public import ReasLib.Analysis.KurdykaLojasiewicz.Basic

/-!
# Uniform Kurdyka–Łojasiewicz inequalities on compact sets

On a compact constant-value set of Kurdyka–Łojasiewicz points, a finite
neighborhood cover gives a common positive level-band height and a common
desingularizer obtained by summing local desingularizers. The resulting
bound holds on a metric thickening of the set.

The module treats real and extended-real objectives with an extended
nonnegative slope. When the local inequalities use square-root
desingularizers, the uniform bound retains that exponent and uses a
single coefficient.
-/

@[expose] public section

section
open Set Filter Topology BigOperators

private lemma desingularizer_finite_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → ℝ → ℝ} {η : ι → ℝ} {δ : ℝ}
    (hφ : ∀ i ∈ s, IsKLDesingularizer (φ i) (η i)) (hδ : ∀ i ∈ s, δ ≤ η i) :
    IsKLDesingularizer (fun r => ∑ i ∈ s, φ i r) δ := by
  have hband (i) (hi : i ∈ s) : Ioo 0 δ ⊆ Ioo 0 (η i) :=
    fun _ hr => ⟨hr.1,hr.2.trans_le (hδ i hi)⟩
  refine ⟨⟨convex_Ico _ _,?_⟩,?_,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [smul_eq_mul] using (hφ i hi).1.2
      (⟨hx.1,hx.2.trans_le (hδ i hi)⟩ : x ∈ Ico 0 (η i))
      (⟨hy.1,hy.2.trans_le (hδ i hi)⟩ : y ∈ Ico 0 (η i)) ha hb hab
  · exact Finset.sum_eq_zero fun i hi => (hφ i hi).2.1
  · exact ContDiffOn.sum fun i hi => (hφ i hi).2.2.1.mono (hband i hi)
  · exact tendsto_finsetSum s (fun i hi => (hφ i hi).2.2.2.1)
  · intro r hr
    rw [deriv_fun_sum fun i hi => differentiableAt_of_deriv_ne_zero
      ((hφ i hi).2.2.2.2 r (hband i hi hr)).ne']
    exact Finset.sum_pos (fun i hi => (hφ i hi).2.2.2.2 r (hband i hi hr)) hs

/- A compact constant-value set of KL points has a common desingularizer and one
neighborhood, for an arbitrary extended-real slope in a pseudometric space. -/
theorem IsCompact.exists_uniform_kl_inequality {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {slope : X → ENNReal} {Ω : Set X} (hcompact : IsCompact Ω)
    (hKL : ∀ x ∈ Ω, HasKLAt f slope x) (hconst : ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y) :
    ∃ ε > 0, ∃ η > 0, ∃ φ, IsKLDesingularizer φ η ∧ ∀ u ∈ Ω,
      ∀ x ∈ Metric.thickening ε Ω ∩ {y | f u < f y ∧ f y < f u+η},
      1 ≤ ENNReal.ofReal (deriv φ (f x-f u))*slope x := by
  classical
  by_cases he : Ω = ∅
  · refine ⟨1,by norm_num,1,by norm_num,fun r => r,?_,?_⟩
    · simpa only [one_mul] using IsKLDesingularizer.linear (by norm_num : 0 < (1 : ℝ)) 1
    · simp only [he,mem_empty_iff_false,false_implies,implies_true]
  have hn : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr he
  have hloc : ∀ i : Ω, ∃ η ∈ Ioi 0, ∃ U ∈ 𝓝 (i : X), ∃ φ,
      IsKLDesingularizer φ η ∧ ∀ x ∈ U ∩ {y | f i < f y ∧ f y < f i+η},
      1 ≤ ENNReal.ofReal (deriv φ (f x-f i))*slope x := fun i => hKL i i.property
  choose η hη U hU φ hφ hineq using hloc
  obtain ⟨s,hs⟩ := hcompact.elim_nhds_subcover_nhdsSet' (fun x hx => U ⟨x,hx⟩)
    (fun x hx => hU ⟨x,hx⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (subset_of_mem_nhdsSet hs hx)
    exact ⟨i,hi⟩
  obtain ⟨ε,hε,hεU⟩ := (Metric.mem_nhdsSet_iff hcompact).mp hs
  let δ := s.inf' hsne η
  have hδ : 0 < δ := (Finset.lt_inf'_iff hsne).mpr (fun i hi => hη i)
  have hδη (i) (hi : i ∈ s) : δ ≤ η i := Finset.inf'_le _ hi
  let Φ := fun r => ∑ i ∈ s, φ i r
  have hΦ : IsKLDesingularizer Φ δ := desingularizer_finite_sum s hsne (fun i hi => hφ i) hδη
  refine ⟨ε,hε,δ,hδ,Φ,hΦ,?_⟩
  intro u hu x hx
  obtain ⟨i,hi,hxU⟩ := mem_iUnion₂.mp (hεU hx.1)
  have heq : f i = f u := hconst i i.property u hu
  have hband : 0 < f x-f u ∧ f x-f u < δ := by constructor <;> linarith [hx.2.1,hx.2.2]
  have hr (j) (hj : j ∈ s) : f x-f u ∈ Ioo 0 (η j) :=
    ⟨hband.1,hband.2.trans_le (hδη j hj)⟩
  have hlocal := hineq i x ⟨hxU,by rw [heq]; exact ⟨hx.2.1,by linarith [hx.2.2,hδη i hi]⟩⟩
  rw [heq] at hlocal
  have hsum : deriv Φ (f x-f u) = ∑ j ∈ s, deriv (φ j) (f x-f u) :=
    deriv_fun_sum fun j hj => differentiableAt_of_deriv_ne_zero ((hφ j).2.2.2.2 _ (hr j hj)).ne'
  have hle : deriv (φ i) (f x-f u) ≤ deriv Φ (f x-f u) := by
    rw [hsum]
    exact Finset.single_le_sum (fun j hj => ((hφ j).2.2.2.2 _ (hr j hj)).le) hi
  exact hlocal.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)

/- A compact set of EReal KL points at a common finite level has a uniform
finite-band inequality. A local proof-only finite-value chart fills nonfinite
points with that level, which excludes them from the strict upper band; it does
not represent the objective or its subdifferentials at nonfinite points. -/
theorem IsCompact.exists_uniform_kl_inequality_ereal {X : Type*} [PseudoMetricSpace X]
    {F : X → EReal} {slope : X → ENNReal} {Ω : Set X} {ℓ : ℝ}
    (hcompact : IsCompact Ω) (hKL : ∀ x ∈ Ω, HasKLAtEReal F slope x)
    (hlevel : ∀ x ∈ Ω, F x = (ℓ:EReal)) :
    ∃ ε > 0, ∃ η > 0, ∃ φ, IsKLDesingularizer φ η ∧
      ∀ y ∈ Metric.thickening ε Ω, ∀ b : ℝ, F y = (b:EReal) →
        ℓ < b ∧ b < ℓ+η →
          1 ≤ ENNReal.ofReal (deriv φ (b-ℓ))*slope y := by
  classical
  let R : X → ℝ := fun y => if h : ∃ b : ℝ, F y = (b:EReal) then Classical.choose h else ℓ
  have hR (y : X) (b : ℝ) (hb : F y = (b:EReal)) : R y = b := by
    have hfinite : ∃ c : ℝ, F y = (c:EReal) := ⟨b,hb⟩
    dsimp only [R]
    rw [dite_eq_left hfinite]
    exact EReal.coe_injective ((Classical.choose_spec hfinite).symm.trans hb)
  have hfinite_of_gt (y : X) (hy : ℓ < R y) : F y = (R y:EReal) := by
    by_cases h : ∃ b : ℝ, F y = (b:EReal)
    · rw [hR y (Classical.choose h) (Classical.choose_spec h)]
      exact Classical.choose_spec h
    · simp [R,h] at hy
  have hscalar (x : X) (hx : x ∈ Ω) : HasKLAt R slope x := by
    exact (hKL x hx).hasKLAt_of_finite_band (hlevel x hx) hR hfinite_of_gt
  have hconst : ∀ x ∈ Ω, ∀ y ∈ Ω, R x = R y := by
    intro x hx y hy
    rw [hR x ℓ (hlevel x hx),hR y ℓ (hlevel y hy)]
  obtain ⟨ε,hε,η,hη,φ,hφ,hineq⟩ := hcompact.exists_uniform_kl_inequality hscalar hconst
  refine ⟨ε,hε,η,hη,φ,hφ,?_⟩
  intro y hy b hb hband
  obtain ⟨u,hu,_⟩ := Metric.mem_thickening_iff.mp hy
  have huval : R u = ℓ := hR u ℓ (hlevel u hu)
  have hyval : R y = b := hR y b hb
  have hh := hineq u hu y ⟨hy,by simpa only [mem_ofPred_eq,huval,hyval] using hband⟩
  simpa only [huval,hyval] using hh

/- Compact uniformization preserves a common square-root exponent while
merging local coefficients and energy bands. The slope may be infinite. -/
theorem IsCompact.exists_uniform_sqrt_kl_inequality {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {slope : X → ENNReal} {Ω : Set X} (hcompact : IsCompact Ω)
    (hlocal : ∀ u ∈ Ω, ∃ A > 0, ∃ η > 0, ∃ U ∈ 𝓝 u,
      ∀ y ∈ U, f u < f y → f y < f u+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (f y-f u)))*slope y)
    (hconst : ∀ u ∈ Ω, ∀ v ∈ Ω, f u=f v) :
    ∃ ε > 0, ∃ η > 0, ∃ A > 0, ∀ u ∈ Ω,
      ∀ y ∈ Metric.thickening ε Ω, f u < f y → f y < f u+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (f y-f u)))*slope y := by
  classical
  by_cases he : Ω=∅
  · refine ⟨1,by norm_num,1,by norm_num,1,by norm_num,?_⟩
    simp only [he,mem_empty_iff_false,false_implies,implies_true]
  have hn : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr he
  have hl : ∀ i : Ω, ∃ A > 0, ∃ η > 0, ∃ U ∈ 𝓝 (i:X),
      ∀ y ∈ U, f i < f y → f y < f i+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (f y-f i)))*slope y :=
    fun i => hlocal i i.property
  choose A hA η hη U hU hineq using hl
  obtain ⟨s,hs⟩ := hcompact.elim_nhds_subcover_nhdsSet' (fun x hx => U ⟨x,hx⟩)
    (fun x hx => hU ⟨x,hx⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (subset_of_mem_nhdsSet hs hx)
    exact ⟨i,hi⟩
  obtain ⟨ε,hε,hεU⟩ := (Metric.mem_nhdsSet_iff hcompact).mp hs
  let δ := s.inf' hsne η
  let B := s.sup' hsne A
  have hδ : 0 < δ := (Finset.lt_inf'_iff hsne).mpr (fun i _ => hη i)
  have hB : 0 < B := by
    obtain ⟨i,hi⟩ := hsne
    exact (hA i).trans_le (Finset.le_sup' A hi)
  refine ⟨ε,hε,δ,hδ,B,hB,?_⟩
  intro u hu y hy hlow hhigh
  obtain ⟨i,hi,hyU⟩ := mem_iUnion₂.mp (hεU hy)
  have heq : f i=f u := hconst i i.property u hu
  have hηi : δ ≤ η i := Finset.inf'_le _ hi
  have hh := hineq i y hyU (by simpa only [heq] using hlow)
    (by rw [heq];linarith)
  rw [heq] at hh
  exact hh.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Finset.le_sup' A hi) (by positivity))) _)

/- Local square-root inequalities at a common finite EReal level have a uniform
coefficient and neighbourhood on a finite positive band near the compact set.
Nearby infinite values remain outside that band. -/
theorem IsCompact.exists_uniform_sqrt_kl_inequality_ereal {X : Type*} [PseudoMetricSpace X]
    {F : X → EReal} {slope : X → ENNReal} {Ω : Set X} {ℓ : ℝ}
    (hcompact : IsCompact Ω) (hlevel : ∀ u ∈ Ω, F u=(ℓ:EReal))
    (hlocal : ∀ u ∈ Ω, ∃ A > 0, ∃ η > 0, ∃ U ∈ 𝓝 u,
      ∀ y ∈ U, ∀ b : ℝ, F y=(b:EReal) → ℓ < b → b < ℓ+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (b-ℓ)))*slope y) :
    ∃ ε > 0, ∃ η > 0, ∃ A > 0,
      ∀ y ∈ Metric.thickening ε Ω, ∀ b : ℝ, F y=(b:EReal) → ℓ < b → b < ℓ+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (b-ℓ)))*slope y := by
  classical
  let R : X → ℝ := fun y => if h : ∃ b : ℝ, F y=(b:EReal) then Classical.choose h else ℓ
  have hR (y : X) (b : ℝ) (hb : F y=(b:EReal)) : R y=b := by
    have hh : ∃ c : ℝ, F y=(c:EReal) := ⟨b,hb⟩
    dsimp only [R]
    rw [dite_eq_left hh]
    exact EReal.coe_injective ((Classical.choose_spec hh).symm.trans hb)
  have hfinite (y : X) (hy : ℓ < R y) : F y=(R y:EReal) := by
    by_cases h : ∃ b : ℝ, F y=(b:EReal)
    · rw [hR y (Classical.choose h) (Classical.choose_spec h)]
      exact Classical.choose_spec h
    · simp [R,h] at hy
  have hl : ∀ u ∈ Ω, ∃ A > 0, ∃ η > 0, ∃ U ∈ 𝓝 u,
      ∀ y ∈ U, R u < R y → R y < R u+η →
        1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (R y-R u)))*slope y := by
    intro u hu
    obtain ⟨A,hA,η,hη,U,hU,h⟩ := hlocal u hu
    refine ⟨A,hA,η,hη,U,hU,?_⟩
    intro y hy hlow hhigh
    have huR : R u=ℓ := hR u ℓ (hlevel u hu)
    rw [huR] at hlow hhigh ⊢
    exact h y hy (R y) (hfinite y hlow) hlow hhigh
  obtain ⟨ε,hε,η,hη,A,hA,h⟩ := hcompact.exists_uniform_sqrt_kl_inequality hl
    (fun u hu v hv => (hR u ℓ (hlevel u hu)).trans (hR v ℓ (hlevel v hv)).symm)
  refine ⟨ε,hε,η,hη,A,hA,?_⟩
  intro y hy b hb hlow hhigh
  obtain ⟨u,hu,_⟩ := Metric.mem_thickening_iff.mp hy
  have huR : R u=ℓ := hR u ℓ (hlevel u hu)
  have hyR : R y=b := hR y b hb
  simpa only [huR,hyR] using h u hu y hy (by simpa only [huR,hyR] using hlow)
    (by simpa only [huR,hyR] using hhigh)
