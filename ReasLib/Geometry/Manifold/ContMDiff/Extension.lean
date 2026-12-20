/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Extending smooth maps near a compact set

A finite collection of chart bumps suffices on a compact set, even on a
manifold which is not σ-compact. One cutoff works for an entire family of
maps, with no finiteness condition on the family.
-/

open Set Filter Function
open scoped Manifold Topology ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ∞} [IsManifold I n M]

/-- Chart bumps have the differentiability of the atlas. -/
theorem SmoothBumpFunction.contMDiff_of_isManifold {x : M} (f : SmoothBumpFunction I x) :
    ContMDiff I 𝓘(ℝ, ℝ) n f := by
  refine contMDiff_of_tsupport fun y hy => ?_
  have hs : y ∈ (chartAt H x).source := f.tsupport_subset_chartAt_source hy
  apply ContMDiffAt.congr_of_eventuallyEq ?_ (f.eqOn_source.eventuallyEq_of_mem
    ((chartAt H x).open_source.mem_nhds hs))
  exact f.contDiffAt.contMDiffAt.comp _ (contMDiffAt_extChartAt' hs)

omit [IsManifold I n M] in
/-- Choose finitely many bumps subordinate to a neighborhood at each point.
The indices retain the original centers. -/
theorem IsCompact.exists_finite_smoothBumpCovering
    {K : Set M} (hK : IsCompact K) (U : M → Set M) (hU : ∀ x ∈ K, U x ∈ nhds x) :
    ∃ (t : Finset K) (ρ : SmoothBumpCovering t I M K),
      ∀ i, ρ.c i = (i.val : M) ∧ tsupport (ρ i) ⊆ U (i.val : M) := by
  classical
  have hb (x : K) : ∃ b : SmoothBumpFunction I (x : M), tsupport b ⊆ U x := by
    obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.mp
      (hU x x.property)
    exact ⟨b, hb⟩
  choose b hb using hb
  let W (x : K) := interior {y : M | b x y = 1}
  have hcover : K ⊆ ⋃ x : K, W x := by
    intro x hx
    refine mem_iUnion_of_mem ⟨x, hx⟩ ?_
    exact mem_interior_iff_mem_nhds.mpr (b ⟨x, hx⟩).eventuallyEq_one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun _ ↦ isOpen_interior) hcover
  refine ⟨t, {
    c := fun i ↦ i.val.val
    toFun := fun i ↦ b i.val
    c_mem' := fun i ↦ i.val.property
    locallyFinite' := locallyFinite_of_finite _
    eventuallyEq_one' := ?_ }, fun i ↦ ⟨rfl, hb i.val⟩⟩
  intro x hx
  obtain ⟨i, hi, hxW⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨⟨i, hi⟩, mem_interior_iff_mem_nhds.mp hxW⟩

/-- A cutoff supported in the prescribed open set, equal to one on a
neighborhood of the compact set. No global countability assumption is needed. -/
theorem IsCompact.exists_contMDiff_cutoff {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) n χ ∧ HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 ∧ tsupport χ ⊆ U ∧ Set.range χ ⊆ Icc 0 1 := by
  classical
  obtain ⟨t, b, hb⟩ := hK.exists_finite_smoothBumpCovering (I := I) (fun _ => U)
    fun _ hx => hU.mem_nhds (hKU hx)
  let χ (x : M) := 1 - ∏ i, (1 - b i x)
  have hc : IsCompact (⋃ i, tsupport (b i)) :=
    isCompact_iUnion fun i => (b i).hasCompactSupport
  have hs : tsupport χ ⊆ ⋃ i, tsupport (b i) := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    by_contra h
    have hzero (i : t) : b i x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)
    exact hx (by simp [χ, hzero])
  refine ⟨χ, ?_, hc.of_isClosed_subset (isClosed_tsupport _) hs, ?_,
    hs.trans (iUnion_subset fun i => (hb i).2), range_subset_iff.mpr fun x => ?_⟩
  · exact contMDiff_const.sub (contMDiff_finsetProd (f := fun i x => 1 - b i x)
      fun i _ => contMDiff_const.sub (b i).contMDiff_of_isManifold)
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    obtain ⟨i, hi⟩ := b.eventuallyEq_one' x hx
    filter_upwards [hi] with y hy
    have hprod : ∏ j, (1 - b j y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hy.symm)
    simp only [χ, hprod, sub_zero, Pi.one_apply]
  · have h (i : t) (_ : i ∈ Finset.univ) : 0 ≤ 1 - b i x :=
      sub_nonneg.mpr (b i).mem_Icc.2
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ h fun i _ =>
      sub_le_self _ (b i).mem_Icc.1), sub_le_self _ (Finset.prod_nonneg h)⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I n M] in
/-- A smooth cutoff supported in an open set localizes a map smooth on that set.
The values chosen for the map outside the set play no role. -/
theorem ContMDiffOn.smul_of_tsupport_subset {f : M → F} {χ : M → ℝ} {U : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ, F) n f U) (hU : IsOpen U) (hχ : ContMDiff I 𝓘(ℝ, ℝ) n χ)
    (hs : tsupport χ ⊆ U) : ContMDiff I 𝓘(ℝ, F) n (fun x => χ x • f x) := by
  have h := (tsupport_smul_subset_left χ f).trans hs
  exact contMDiff_of_tsupport fun x hx => hχ.contMDiffAt.smul
    ((hf x (h hx)).contMDiffAt (hU.mem_nhds (h hx)))

/-- Extend a family of smooth maps with a common neighborhood of agreement. -/
theorem IsCompact.exists_contMDiff_extensions {ι : Type*} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ι → M → F} (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, F) n (f i) U) :
    ∃ (W : Set M) (g : ι → M → F), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ∀ i, ContMDiff I 𝓘(ℝ, F) n (g i) ∧ HasCompactSupport (g i) ∧
        tsupport (g i) ⊆ U ∧ EqOn (g i) (f i) W := by
  obtain ⟨χ, hχ, hc, he, hs, _⟩ := hK.exists_contMDiff_cutoff (I := I) (n := n) hU hKU
  let W := interior {x | χ x = 1} ∩ U
  have hW : K ⊆ W := fun x hx => ⟨mem_interior_iff_mem_nhds.mpr
    (eventually_nhdsSet_iff_forall.mp he x hx), hKU hx⟩
  refine ⟨W, fun i x => χ x • f i x, isOpen_interior.inter hU, hW, inter_subset_right, fun i => ?_⟩
  have hs' := (tsupport_smul_subset_left χ (f i)).trans hs
  refine ⟨(hf i).smul_of_tsupport_subset hU hχ hs, hc.smul_right, hs', fun x hx => ?_⟩
  have hx' : χ x = 1 := interior_subset (s := {x | χ x = 1}) hx.1
  exact congrArg (fun c : ℝ => c • f i x) hx' |>.trans (one_smul ℝ _)

/-- Extend a smooth map across the complement of an open neighborhood,
preserving its germ along a compact set. -/
theorem ContMDiffOn.exists_compactSupport_extension {K U : Set M} {f : M → F}
    (hf : ContMDiffOn I 𝓘(ℝ, F) n f U) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g, ContMDiff I 𝓘(ℝ, F) n g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ g =ᶠ[𝓝ˢ K] f := by
  obtain ⟨W, g, hW, hKW, _, hg⟩ := hK.exists_contMDiff_extensions hU hKU
    (f := fun _ : Unit => f) fun _ => hf
  exact ⟨g (), (hg ()).1, (hg ()).2.1, (hg ()).2.2.1,
    (hg ()).2.2.2.eventuallyEq_of_mem (hW.mem_nhdsSet.mpr hKW)⟩

/-- A smooth map on an open set agrees locally with a globally smooth map. -/
theorem ContMDiffOn.exists_contMDiff_eventuallyEq {U : Set M} {f : M → F} {x : M}
    (hf : ContMDiffOn I 𝓘(ℝ, F) n f U) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ g, ContMDiff I 𝓘(ℝ, F) n g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, _, _, he⟩ := hf.exists_compactSupport_extension isCompact_singleton hU
    (singleton_subset_iff.mpr hx)
  exact ⟨g, hg, by simpa only [nhdsSet_singleton] using he⟩
