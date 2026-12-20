/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# The gradient Kurdyka–Łojasiewicz inequality

For a real-valued energy on a real Hilbert space, the pointwise property
bounds the product of the desingularizer derivative and the gradient norm
below by one on a local positive energy window. The module also expresses
this property at every cluster point of a map along a filter.

For a sequence contained in a compact set with a common energy at its
cluster points, finitely many local desingularizers can be restricted to
one window and summed. The resulting gradient inequality applies to all
sufficiently late iterates whose energy gap lies in the window.
-/

public section

open Filter Set Topology

namespace KurdykaLojasiewicz

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type v}

/-- An energy has the Kurdyka--Łojasiewicz property at a point when a positive
energy window admits a concave desingularizer with positive derivative whose
gradient inequality holds locally above the energy of the point. -/
@[expose] def HasAt (energy : H → ℝ) (xBar : H) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ φ : ℝ → ℝ,
    IsDesingularizer η φ ∧
      ∀ᶠ x in 𝓝 xBar,
        energy xBar < energy x → energy x < energy xBar + η →
          1 ≤ deriv φ (energy x - energy xBar) * ‖gradient energy x‖

/-- The Kurdyka--Łojasiewicz property exposes its energy window, desingularizer,
regularity conditions, and local gradient inequality. -/
theorem hasAt_iff (energy : H → ℝ) (xBar : H) :
    HasAt energy xBar ↔
      ∃ η : ℝ, 0 < η ∧ ∃ φ : ℝ → ℝ,
        IsDesingularizer η φ ∧
          ∀ᶠ x in 𝓝 xBar,
            energy xBar < energy x → energy x < energy xBar + η →
              1 ≤ deriv φ (energy x - energy xBar) * ‖gradient energy x‖ := Iff.rfl

/-- An energy has the Kurdyka--Łojasiewicz property at every cluster point of a
map along a filter. -/
@[expose] def HasAtClusterPoints (energy : H → ℝ) (l : Filter ι) (u : ι → H) : Prop :=
  ∀ xBar, MapClusterPt xBar l u → HasAt energy xBar

/-- The cluster-point Kurdyka--Łojasiewicz hypothesis is pointwise `HasAt` at
every mapped cluster point. -/
theorem hasAtClusterPoints_iff (energy : H → ℝ) (l : Filter ι) (u : ι → H) :
    HasAtClusterPoints energy l u ↔
      ∀ xBar, MapClusterPt xBar l u → HasAt energy xBar := Iff.rfl

/-- A desingularizer remains a desingularizer after
restricting its positive energy window. -/
private lemma isDesingularizer_of_le
    {eta eta' : ℝ} {phi : ℝ → ℝ}
    (hPhi : KurdykaLojasiewicz.IsDesingularizer eta phi)
    (hEta : eta' ≤ eta) :
    KurdykaLojasiewicz.IsDesingularizer eta' phi := by
  rw [KurdykaLojasiewicz.isDesingularizer_iff] at hPhi ⊢
  rcases hPhi with ⟨hMaps, hContinuous, hZero, hContDiff, hDeriv, hConcave⟩
  have hIco : Set.Ico 0 eta' ⊆ Set.Ico 0 eta := by
    intro x hx
    exact ⟨hx.1, hx.2.trans_le hEta⟩
  have hIoo : Set.Ioo 0 eta' ⊆ Set.Ioo 0 eta := by
    intro x hx
    exact ⟨hx.1, hx.2.trans_le hEta⟩
  -- Restrict each defining regularity and positivity property to the smaller interval.
  refine ⟨hMaps.mono hIco Set.Subset.rfl, hContinuous.mono hIco, hZero,
    hContDiff.mono hIoo, ?_, ⟨convex_Ico 0 eta', ?_⟩⟩
  · intro x hx
    exact hDeriv x (hIoo hx)
  · intro x hx y hy a b ha hb hab
    exact hConcave.2 (hIco hx) (hIco hy) ha hb hab

/-- A nonempty finite sum of desingularizers on a
common window is again a desingularizer on that window. -/
private lemma isDesingularizer_finsetSum
    {index : Type*} (s : Finset index) (hNonempty : s.Nonempty)
    (eta : ℝ) (phi : index → ℝ → ℝ)
    (hPhi : ∀ i ∈ s, KurdykaLojasiewicz.IsDesingularizer eta (phi i)) :
    KurdykaLojasiewicz.IsDesingularizer eta
      (fun x ↦ ∑ i ∈ s, phi i x) := by
  classical
  simp only [KurdykaLojasiewicz.isDesingularizer_iff] at hPhi ⊢
  have hConcaveSum : ∀ t : Finset index,
      (∀ i ∈ t, ConcaveOn ℝ (Set.Ico 0 eta) (phi i)) →
        ConcaveOn ℝ (Set.Ico 0 eta) (fun x ↦ ∑ i ∈ t, phi i x) := by
    intro t hConcave
    induction t using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (concaveOn_const (0 : ℝ) (convex_Ico 0 eta))
    | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hConcave i (Finset.mem_insert_self i t)).add
          (ih fun j hj ↦ hConcave j (Finset.mem_insert_of_mem hj))
  -- Verify the six defining properties componentwise over the finite family.
  refine ⟨?_, ?_, ?_, ?_, ?_, hConcaveSum s fun i hi ↦ (hPhi i hi).2.2.2.2.2⟩
  · intro x hx
    simp only [Set.mem_Ici]
    exact Finset.sum_nonneg fun i hi ↦ (hPhi i hi).1 hx
  · exact tendsto_finsetSum s fun i hi ↦ (hPhi i hi).2.1
  · exact Finset.sum_eq_zero fun i hi ↦ (hPhi i hi).2.2.1
  · exact ContDiffOn.sum fun i hi ↦ (hPhi i hi).2.2.2.1
  · intro x hx
    have hDifferentiable : ∀ i ∈ s, DifferentiableAt ℝ (phi i) x := by
      intro i hi
      exact ((hPhi i hi).2.2.2.1 x hx).differentiableWithinAt (by norm_num)
        |>.differentiableAt (isOpen_Ioo.mem_nhds hx)
    rw [deriv_fun_sum hDifferentiable]
    exact Finset.sum_pos (fun i hi ↦ (hPhi i hi).2.2.2.2.1 x hx) hNonempty

/-- If a sequence lies in a compact set and the energy has the gradient
Kurdyka--Łojasiewicz property at each cluster point, with the same energy at
all cluster points, one window and one desingularizer give the gradient
inequality at all sufficiently late iterates in that window. -/
theorem eventually_uniformKL_of_compactCluster
    (energy : H → ℝ) (u : ℕ → H)
    (K : Set (H)) (hKCompact : IsCompact K)
    (hKRange : ∀ k, u k ∈ K)
    (hKL : KurdykaLojasiewicz.HasAtClusterPoints energy atTop u)
    (energyLimit : ℝ)
    (hClusterEnergy : ∀ x,
      MapClusterPt x atTop u → energy x = energyLimit) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ phi : ℝ → ℝ,
      KurdykaLojasiewicz.IsDesingularizer eta phi ∧
        ∀ᶠ k in atTop,
          energyLimit < energy (u k) → energy (u k) < energyLimit + eta →
            1 ≤ deriv phi (energy (u k) - energyLimit) *
              ‖gradient energy (u k)‖ := by
  classical
  -- Intersect compact containment with the closed set of mapped cluster points.
  let omega : Set (H) :=
    K ∩ {x | MapClusterPt x atTop u}
  have hClusterClosed : IsClosed {x | MapClusterPt x atTop u} := by
    change IsClosed {x | ClusterPt x (Filter.map u atTop)}
    exact isClosed_setOfPred_clusterPt
  have hOmegaCompact : IsCompact omega := by
    exact hKCompact.inter_right hClusterClosed
  have hMapRange : Filter.map u atTop ≤ Filter.principal K := by
    rw [le_principal_iff]
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall hKRange)
  obtain ⟨xCluster, hxK, hxCluster⟩ := hKCompact.exists_mapClusterPt hMapRange
  have hOmegaNonempty : omega.Nonempty :=
    ⟨xCluster, hxK, hxCluster⟩
  -- Choose the local KL data pointwise, then compactness reduces them to a
  -- nonempty finite family of neighborhoods.
  have hLocalData : ∀ x : omega, ∃ eta : ℝ, 0 < eta ∧ ∃ phi : ℝ → ℝ,
      KurdykaLojasiewicz.IsDesingularizer eta phi ∧
        ∀ᶠ y in 𝓝 (x : H),
          energy x < energy y → energy y < energy x + eta →
            1 ≤ deriv phi (energy y - energy x) * ‖gradient energy y‖ := by
    intro x
    exact (KurdykaLojasiewicz.hasAt_iff energy x).1
      ((KurdykaLojasiewicz.hasAtClusterPoints_iff energy atTop u).1 hKL x x.2.2)
  choose localEta hLocalEta localPhi hLocalPhi hLocalInequality using hLocalData
  let neighborhood : omega → Set (H) := fun x ↦
    {y | energy x < energy y → energy y < energy x + localEta x →
      1 ≤ deriv (localPhi x) (energy y - energy x) * ‖gradient energy y‖}
  have hNeighborhood : ∀ x : omega, neighborhood x ∈ 𝓝 (x : H) := by
    intro x
    change ∀ᶠ y in 𝓝 (x : H),
      energy x < energy y → energy y < energy x + localEta x →
        1 ≤ deriv (localPhi x) (energy y - energy x) * ‖gradient energy y‖
    exact hLocalInequality x
  obtain ⟨cover, hCover⟩ := hOmegaCompact.elim_nhds_subcover_nhdsSet'
    (fun x hx ↦ neighborhood ⟨x, hx⟩)
    (fun x hx ↦ hNeighborhood ⟨x, hx⟩)
  have hOmegaSubset : omega ⊆ ⋃ x ∈ cover, neighborhood x :=
    subset_of_mem_nhdsSet hCover
  have hCoverNonempty : cover.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    obtain ⟨x, hx⟩ := hOmegaNonempty
    have hxUnion := hOmegaSubset hx
    rw [hEmpty] at hxUnion
    simp at hxUnion
  let eta : ℝ := cover.inf' hCoverNonempty localEta
  have hEtaPos : 0 < eta := by
    dsimp only [eta]
    exact (Finset.lt_inf'_iff hCoverNonempty).2 fun i hi ↦ hLocalEta i
  have hEtaLe : ∀ i ∈ cover, eta ≤ localEta i := by
    intro i hi
    exact Finset.inf'_le localEta hi
  let phi : ℝ → ℝ := fun t ↦ ∑ i ∈ cover, localPhi i t
  have hRestricted : ∀ i ∈ cover,
      KurdykaLojasiewicz.IsDesingularizer eta (localPhi i) := by
    intro i hi
    exact isDesingularizer_of_le (hLocalPhi i) (hEtaLe i hi)
  have hPhi : KurdykaLojasiewicz.IsDesingularizer eta phi := by
    exact isDesingularizer_finsetSum cover hCoverNonempty eta localPhi hRestricted
  -- Every sufficiently late iterate lies in the finite cover; the derivative
  -- of the sum dominates the selected local derivative there.
  have hApproachOmega : Tendsto u atTop (nhdsSet omega) := by
    exact hKCompact.tendsto_nhdsSet_of_mapClusterPt
      (Filter.Eventually.of_forall hKRange) fun x hxK hxCluster ↦ ⟨hxK, hxCluster⟩
  have hEventuallyCovered : ∀ᶠ k in atTop,
      u k ∈ ⋃ x ∈ cover, neighborhood x :=
    hApproachOmega hCover
  refine ⟨eta, hEtaPos, phi, hPhi, ?_⟩
  filter_upwards [hEventuallyCovered] with k hkCovered
  intro hAbove hBelow
  rcases Set.mem_iUnion.1 hkCovered with ⟨i, hkCovered⟩
  rcases Set.mem_iUnion.1 hkCovered with ⟨hiCover, hiNeighborhood⟩
  have hCenter : energy i = energyLimit := hClusterEnergy i i.2.2
  have hChart : 1 ≤ deriv (localPhi i) (energy (u k) - energyLimit) *
      ‖gradient energy (u k)‖ := by
    have hWindow : energyLimit + eta ≤ energyLimit + localEta i := by
      linarith [hEtaLe i hiCover]
    rw [← hCenter]
    exact hiNeighborhood (by rwa [hCenter])
      (by rw [hCenter]; exact hBelow.trans_le hWindow)
  have hGap : energy (u k) - energyLimit ∈ Set.Ioo 0 eta :=
    ⟨sub_pos.mpr hAbove, sub_lt_iff_lt_add'.mpr hBelow⟩
  have hDifferentiable : ∀ j ∈ cover,
      DifferentiableAt ℝ (localPhi j) (energy (u k) - energyLimit) := by
    intro j hj
    have hRestrictedSpec :=
      (KurdykaLojasiewicz.isDesingularizer_iff eta (localPhi j)).1
        (hRestricted j hj)
    exact (hRestrictedSpec.2.2.2.1 _ hGap).differentiableWithinAt (by norm_num)
      |>.differentiableAt (isOpen_Ioo.mem_nhds hGap)
  have hComponentLe : deriv (localPhi i) (energy (u k) - energyLimit) ≤
      deriv phi (energy (u k) - energyLimit) := by
    dsimp only [phi]
    rw [deriv_fun_sum hDifferentiable]
    apply Finset.single_le_sum _ hiCover
    intro j hj
    have hRestrictedSpec :=
      (KurdykaLojasiewicz.isDesingularizer_iff eta (localPhi j)).1
        (hRestricted j hj)
    exact (hRestrictedSpec.2.2.2.2.1 _ hGap).le
  exact hChart.trans
    (mul_le_mul_of_nonneg_right hComponentLe (norm_nonneg _))

end KurdykaLojasiewicz

end
