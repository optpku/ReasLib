/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Calculus.ContDiff.SupportBounds

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smooth cutoffs on manifolds and normed spaces

A centered smooth bump takes values in `[0, 1]` and equals one on its
inner closed ball. Its function support is the outer open ball, and its
topological support is the outer closed ball. In finite dimensions that
support is compact and each fixed order of Fréchet derivative is globally
bounded.

For a compact set inside an open set one can prescribe the open support or
require the topological support to be compactly contained in the open set.
Both choices leave a neighborhood on which the cutoff is exactly one.
On the real line the same construction gives intervals with a smooth
plateau and smooth kernels of prescribed support and unit Mellin mass.
-/

public section

noncomputable section

open Set
open scoped ContDiff

universe u

namespace SmoothCutoff

section Centered

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth cutoff centered at `c`, equal to one on the inner closed ball and supported
in the outer ball. -/
noncomputable def centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) : E → ℝ :=
  (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c)

/-- The centered cutoff is infinitely differentiable. -/
theorem contDiff_centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) : ContDiff ℝ ∞ (centeredBump c rIn rOut hrIn hr) := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).contDiff

/-- The centered cutoff equals one on its inner closed ball. -/
theorem centeredBump_eq_one_of_mem_closedBall (c : E) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hr : rIn < rOut) {x : E}
    (hx : x ∈ Metric.closedBall c rIn) : centeredBump c rIn rOut hrIn hr x = 1 := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).one_of_mem_closedBall hx

/-- The topological support of the centered cutoff is its outer closed ball. -/
theorem tsupport_centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) :
    tsupport (centeredBump c rIn rOut hrIn hr) = Metric.closedBall c rOut := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).tsupport_eq

/-- The function support of the centered cutoff is its outer open ball. -/
theorem support_centeredBump (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) :
    Function.support (centeredBump c rIn rOut hrIn hr) = Metric.ball c rOut := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).support_eq

/-- The centered cutoff takes values in the unit interval. -/
theorem centeredBump_nonneg_le_one (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hr : rIn < rOut) (x : E) :
    0 ≤ centeredBump c rIn rOut hrIn hr x ∧ centeredBump c rIn rOut hrIn hr x ≤ 1 := by
  constructor
  · simpa only [centeredBump] using
      (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).nonneg' x
  · simpa only [centeredBump] using
      (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).le_one

/-- In finite-dimensional spaces the centered cutoff has compact support. -/
theorem hasCompactSupport_centeredBump [FiniteDimensional ℝ E] (c : E) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hr : rIn < rOut) :
    HasCompactSupport (centeredBump c rIn rOut hrIn hr) := by
  simpa only [centeredBump] using
    (⟨rIn, rOut, hrIn, hr⟩ : ContDiffBump c).hasCompactSupport

/-- Every fixed iterated derivative of a finite-dimensional centered cutoff has a global
nonnegative norm bound. -/
theorem exists_norm_iteratedFDeriv_centeredBump_le [FiniteDimensional ℝ E] (n : ℕ)
    (c : E) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖iteratedFDeriv ℝ n (centeredBump c rIn rOut hrIn hr) x‖ ≤ C := by
  exact HasCompactSupport.exists_norm_iteratedFDeriv_le
    (hasCompactSupport_centeredBump c rIn rOut hrIn hr)
    ((contDiff_centeredBump c rIn rOut hrIn hr).of_le (mod_cast le_top))

/-- The first derivative of a finite-dimensional centered cutoff has a global norm bound. -/
theorem exists_norm_fderiv_centeredBump_le [FiniteDimensional ℝ E] (c : E) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (centeredBump c rIn rOut hrIn hr) x‖ ≤ C := by
  exact HasCompactSupport.exists_norm_fderiv_le
    (hasCompactSupport_centeredBump c rIn rOut hrIn hr)
    ((contDiff_centeredBump c rIn rOut hrIn hr).of_le (mod_cast le_top))

/-- The second derivative of a finite-dimensional centered cutoff has a global norm bound. -/
theorem exists_norm_secondFDeriv_centeredBump_le [FiniteDimensional ℝ E] (c : E)
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖fderiv ℝ (fderiv ℝ (centeredBump c rIn rOut hrIn hr)) x‖ ≤ C := by
  exact HasCompactSupport.exists_norm_secondFDeriv_le
    (hasCompactSupport_centeredBump c rIn rOut hrIn hr)
    ((contDiff_centeredBump c rIn rOut hrIn hr).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))

end Centered

open scoped Manifold

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {K U : Set M}

/-- A smooth function supported exactly on an open set, with a plateau on
a neighborhood of a prescribed compact subset. -/
theorem exists_contMDiff_support_eq_one_near
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ range η ⊆ Icc 0 1 ∧
      Function.support η = U ∧ K ⊆ interior {x | η x = 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU h
  obtain ⟨η, hd, hr, hs, ho⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := I) (n := (⊤ : ℕ∞)) hU hL.isClosed hLU
  exact ⟨η, hd, hr, hs, hKL.trans (interior_mono fun x hx ↦ (ho x).mp hx)⟩

/-- A compactly supported smooth cutoff with a plateau on a neighborhood
of a prescribed compact set and topological support inside an open set. -/
theorem exists_compact_contMDiff_one_near
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      K ⊆ interior {x | η x = 1} ∧ range η ⊆ Icc 0 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU h
  obtain ⟨η, hd, hr, hs, ho⟩ := exists_contMDiff_support_eq_one_near I hK isOpen_interior hKL
  have hts : tsupport η ⊆ L := by
    rw [tsupport, hs]
    exact closure_minimal interior_subset hL.isClosed
  exact ⟨η, hd, hL.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hLU, ho, hr⟩

end Manifold

section VectorSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type*} [Zero V]

/-- A function on a finite-dimensional vector space whose topological support is contained in an open set `Ω`
admits a smooth scalar cutoff valued in `[0, 1]` that equals `1` on its topological
support and vanishes pointwise outside `Ω`. -/
theorem exists_contDiff_one_on_tsupport
    {Ω : TopologicalSpace.Opens F}
    {u : F → V}
    (hsub : tsupport u ⊆ (Ω : Set F)) :
    ∃ η : F → ℝ,
      ContDiff ℝ ∞ η ∧
      Set.EqOn η 1 (tsupport u) ∧
      (∀ x ∉ (Ω : Set F), η x = 0) ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) := by
  have hsClosed : IsClosed (tsupport u) := isClosed_tsupport u
  have hsInterior : tsupport u ⊆ interior (Ω : Set F) := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr <| Ω.2.mem_nhds (hsub hx)
  rcases exists_contMDiffMap_one_nhds_of_subset_interior
      (modelWithCornersSelf ℝ F)
      (n := (⊤ : ℕ∞)) hsClosed hsInterior with ⟨η, hη_one, hη_zero, hη_range⟩
  refine ⟨η.1, η.2.contDiff, ?_, hη_zero, hη_range⟩
  -- Equality on a neighborhood of the support restricts to equality on the support.
  intro x hx
  exact Filter.Eventually.self_of_nhdsSet hη_one x hx

/-- For a compact subset `K` of an open domain `Ω`, there is a smooth scalar
cutoff valued in `[0, 1]` that equals `1` on `K` and has compact topological support
contained in `Ω`. -/
theorem exists_compact_contDiff_one_on
    {Ω : TopologicalSpace.Opens F}
    {K : Set F}
    (hK_compact : IsCompact K)
    (hsub : K ⊆ (Ω : Set F)) :
    ∃ η : F → ℝ,
      ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      tsupport η ⊆ (Ω : Set F) ∧
      Set.EqOn η 1 K ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨η, hd, hc, ht, ho, hr⟩ :=
    exists_compact_contMDiff_one_near 𝓘(ℝ, F) hK_compact Ω.2 hsub
  exact ⟨η, hd.contDiff, hc, ht, fun x hx ↦ (interior_subset (s := {x | η x = 1}) (ho hx)),
    fun x ↦ hr ⟨x, rfl⟩⟩

/-- A compactly supported function supported in `Ω`
admits a smooth scalar cutoff that is identically `1` on its topological support
and whose own topological support is compactly contained in `Ω`. -/
theorem exists_compact_contDiff_one_on_tsupport
    {Ω : TopologicalSpace.Opens F}
    {u : F → V}
    (hu_compact : HasCompactSupport u)
    (hsub : tsupport u ⊆ (Ω : Set F)) :
    ∃ η : F → ℝ,
      ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      tsupport η ⊆ (Ω : Set F) ∧
      Set.EqOn η 1 (tsupport u) ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) := by
  exact exists_compact_contDiff_one_on hu_compact.isCompact hsub

end VectorSpace

end SmoothCutoff

open MeasureTheory
open scoped Manifold
namespace Real

/-- On a bounded open interval one can prescribe the support and a closed
plateau simultaneously. -/
theorem exists_smooth_cutoff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (Icc b c).indicator 1 ≤ f ∧ f ≤ (Ioo a d).indicator 1 ∧
      Function.support f = Ioo a d := by
  obtain ⟨f, hd, hr, hs, ho⟩ :=
    SmoothCutoff.exists_contMDiff_support_eq_one_near 𝓘(ℝ, ℝ)
      (isCompact_Icc (a := b) (b := c)) isOpen_Ioo
      (Icc_subset_Ioo hab hcd)
  refine ⟨f, hd.contDiff, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (hs.subset.trans Ioo_subset_Icc_self), ?_, ?_, hs⟩
  · exact Set.indicator_le' (fun x hx ↦ le_of_eq (interior_subset (s := {y | f y = 1}) (ho hx) : f x = 1).symm)
      (fun x _ ↦ (hr ⟨x, rfl⟩).1)
  · intro x
    by_cases hx : x ∈ Ioo a d
    · simpa [hx] using (hr ⟨x, rfl⟩).2
    · have he : f x = 0 := Function.notMem_support.mp (by rw [hs]; exact hx)
      rw [Set.indicator_of_notMem hx, he]

/-- A smooth nonnegative bump of unit multiplicative mass on any open
interval with positive left endpoint. -/
theorem exists_mellin_bump {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ t, 0 ≤ ν t) ∧
      Function.support ν = Ioo a b ∧ ∫ t in Ioi 0, ν t / t = 1 := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨f, hf, _, h0, _, hs⟩ := exists_smooth_cutoff hac hcb
  have hn (x : ℝ) : 0 ≤ f x :=
    le_trans (by simp [Set.indicator, apply_ite]) (h0 x)
  let g x := f x / x
  have hg : Function.support g = Ioo a b := by
    rw [show g = fun x ↦ f x / x from rfl, Function.support_div, hs]
    exact inter_eq_self_of_subset_left fun t ht ↦ (ha.trans ht.1).ne'
  have hgi : Integrable g := by
    rw [← integrableOn_iff_integrable_of_support_subset
      (show Function.support g ⊆ Icc a b by rw [hg]; exact Ioo_subset_Icc_self)]
    exact (hf.continuous.continuousOn.div continuousOn_id
      (fun _ hx ↦ (ha.trans_le hx.1).ne')).integrableOn_compact isCompact_Icc
  have hp : 0 < ∫ t in Ioi 0, g t := by
    rw [integral_pos_iff_support_of_nonneg _ hgi.integrableOn, Measure.restrict_apply'
      measurableSet_Ioi, hg, inter_eq_self_of_subset_left
        (show Ioo a b ⊆ Ioi 0 from fun t ht ↦ ha.trans ht.1), volume_Ioo]
    · exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    · intro t
      by_cases ht : t ∈ Function.support g
      · rw [hg] at ht
        exact div_nonneg (hn t) (ha.trans ht.1).le
      · exact le_of_eq (Function.notMem_support.mp ht).symm
  let C := ∫ t in Ioi 0, g t
  refine ⟨fun t ↦ f t / C, hf.div_const C, fun t ↦ div_nonneg (hn t) hp.le, ?_, ?_⟩
  · rw [Function.support_div, Function.support_const hp.ne', inter_univ, hs]
  · simp only [div_right_comm _ C _, integral_div C]
    exact div_self hp.ne'

end Real
