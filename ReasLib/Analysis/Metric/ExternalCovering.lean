/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
module

public import ReasLib.Analysis.Metric.Packing
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.WithBot

/-!
# Finite external covering numbers and packing numbers

Finite closed-ball nets with ambient centers and strict packings are defined for all
real radii. At nonnegative radii their cardinal invariants agree with Mathlib's
external covering and packing numbers.
-/

@[expose] public section

noncomputable section

open Set Classical
open Metric hiding coveringNumber packingNumber
open scoped NNReal ENNReal

/-- `t` is an `eps`-net for `s` if every point of `s` lies in a closed ball of radius `eps`
centered at some element of `t`. Centers can lie anywhere in the ambient space, and
closed balls allow the same definition at `eps = 0`. -/
def IsENet {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ) (s : Set A) : Prop :=
  s ⊆ ⋃ x ∈ t, closedBall x eps

section CenteredNets

variable {α : Type*} [PseudoMetricSpace α]

open scoped Classical

/-- A centered finite closed-ball `δ`-net of `s` has all its centers in `s`. The radius `δ` is real. -/
def IsSubsetENet (s : Set α) (u : Set α) (δ : ℝ) : Prop :=
  u ⊆ s ∧ ∃ hfin : u.Finite, IsENet hfin.toFinset δ s

/-- A finite subset `u` of `s` is a centered `δ`-net if each point of `s` is within distance `δ` of a point of `u`. -/
lemma IsSubsetENet.of_exists_dist {s u : Set α} {δ : ℝ}
    (hfin : u.Finite) (hsub : u ⊆ s)
    (hcover : ∀ x ∈ s, ∃ y ∈ u, dist x y ≤ δ) :
    IsSubsetENet s u δ := by
  refine ⟨hsub, hfin, ?_⟩
  intro x hx
  obtain ⟨y, hy, hdist⟩ := hcover x hx
  exact mem_iUnion₂.mpr ⟨y, hfin.mem_toFinset.mpr hy, mem_closedBall.mpr hdist⟩

/-- Each point of a set with a centered finite `δ`-net lies within distance `δ` of a center. -/
lemma IsSubsetENet.exists_near {s u : Set α} {δ : ℝ}
    (hcover : IsSubsetENet s u δ) {x : α} (hx : x ∈ s) :
    ∃ y ∈ u, dist x y ≤ δ := by
  obtain ⟨hfin, hnet⟩ := hcover.2
  have hx_cover := hnet hx
  rw [Set.mem_iUnion₂] at hx_cover
  obtain ⟨y, hy, hdist⟩ := hx_cover
  exact ⟨y, hfin.mem_toFinset.mp hy, mem_closedBall.mp hdist⟩

/-- The natural infimum of the sizes of finite centered `δ`-nets of `s`. It is the
minimum when an admissible net exists and is zero when the family of nets is empty. -/
def subsetENetCard (s : Set α) (δ : ℝ) : ℕ :=
  sInf {n | ∃ u : Finset α, IsSubsetENet s u δ ∧ u.card = n}

end CenteredNets

/-- Covering number: the minimal cardinality of a finite `eps`-net, as `WithTop Nat` (`⊤` if no
finite net exists). -/
def coveringNumber {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) : WithTop Nat :=
  sInf {n : WithTop Nat | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop Nat) = n}

/-- `t` is an `eps`-packing for `s` if it is contained in `s` and any two distinct points are
`eps`-separated. -/
def IsPacking {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ) (s : Set A) : Prop :=
  (↑t ⊆ s) ∧ (t : Set A).Pairwise (fun x y => eps < dist x y)

/-- Packing number: the maximal cardinality of a finite `eps`-packing, as `WithTop Nat` (`⊤` if
unbounded). -/
def packingNumber {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) : WithTop Nat :=
  sSup {n : WithTop Nat | ∃ t : Finset A, IsPacking t eps s ∧ (t.card : WithTop Nat) = n}

/-- Any finite net bounds the external covering number by its cardinality. -/
lemma coveringNumber_le_card {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps : ℝ} {s : Set A}
    (h : IsENet t eps s) : coveringNumber eps s ≤ (t.card : WithTop Nat) := by
  unfold coveringNumber
  have : (t.card : WithTop Nat) ∈
      {n : WithTop Nat | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop Nat) = n} :=
    ⟨t, h, rfl⟩
  simpa using (sInf_le this)

/-- The empty set has external covering number zero at every real radius. -/
lemma coveringNumber_empty {A : Type*} [PseudoMetricSpace A] (eps : ℝ) :
    coveringNumber eps (∅ : Set A) = 0 := by
  refine le_antisymm ?upper ?lower
  · have hnet : IsENet (∅ : Finset A) eps (∅ : Set A) := by
      intro x hx
      cases hx
    simpa using (coveringNumber_le_card hnet)
  · exact bot_le

/-!
## Basic properties of epsilon-nets and covering numbers
-/

variable {A : Type*} [PseudoMetricSpace A]

/-- If `t` is an `eps`-net for `s`, each point of `s` is within distance `eps` of some
member of `t`. -/
lemma exists_near_in_net {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) {x : A} (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ eps := by
  have := hnet hx
  rw [mem_iUnion₂] at this
  obtain ⟨y, hy_mem, hy_ball⟩ := this
  exact ⟨y, hy_mem, mem_closedBall.mp hy_ball⟩

/-- At a nonnegative radius, a finite net is a Mathlib cover with the same centers. -/
lemma isENet_iff_isCover {t : Finset A} {eps : ℝ≥0} {s : Set A} :
    IsENet t eps s ↔ Metric.IsCover eps s (t : Set A) := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  rfl

/-- At a nonnegative radius, a finite packing is a separated subset of the target. -/
lemma isPacking_iff_subset_isSeparated {t : Finset A} {eps : ℝ≥0} {s : Set A} :
    IsPacking t eps s ↔ (t : Set A) ⊆ s ∧ Metric.IsSeparated (eps : ℝ≥0∞) (t : Set A) := by
  rw [Metric.isSeparated_iff_pairwise_dist]
  rfl

/-- At a nonnegative radius, the infimum of finite net sizes equals Mathlib's external
covering number. Infinite center sets contribute `⊤` to the infimum. -/
theorem coveringNumber_eq_externalCoveringNumber (eps : ℝ≥0) (s : Set A) :
    coveringNumber eps s = Metric.externalCoveringNumber eps s := by
  apply le_antisymm
  · unfold Metric.externalCoveringNumber
    refine le_iInf₂ fun C hC => ?_
    by_cases hfin : C.Finite
    · have hnet : IsENet hfin.toFinset eps s :=
        isENet_iff_isCover.mpr (by simpa using hC)
      rw [hfin.encard_eq_coe_toFinset_card]
      exact coveringNumber_le_card hnet
    · rw [Set.encard_eq_top_iff.mpr hfin]
      exact le_top
  · unfold coveringNumber
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    change Metric.externalCoveringNumber eps s ≤ (t.card : ℕ∞)
    simpa using (isENet_iff_isCover.mp ht).externalCoveringNumber_le_encard

/-- At a nonnegative radius, the supremum of finite packing sizes equals Mathlib's
packing number. An infinite separated subset yields packings of every finite size. -/
theorem packingNumber_eq_metric_packingNumber (eps : ℝ≥0) (s : Set A) :
    packingNumber eps s = Metric.packingNumber eps s := by
  apply le_antisymm
  · unfold packingNumber
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hsub, hsep⟩ := isPacking_iff_subset_isSeparated.mp ht
    change (t.card : ℕ∞) ≤ Metric.packingNumber eps s
    simpa using hsep.encard_le_packingNumber hsub
  · unfold Metric.packingNumber
    refine iSup_le fun C => iSup_le fun hsub => iSup_le fun hsep => ?_
    by_cases hfin : C.Finite
    · have ht : IsPacking hfin.toFinset eps s :=
        isPacking_iff_subset_isSeparated.mpr (by simpa using And.intro hsub hsep)
      rw [hfin.encard_eq_coe_toFinset_card]
      unfold packingNumber
      exact le_sSup ⟨hfin.toFinset, ht, rfl⟩
    · have htop : (packingNumber eps s : ℕ∞) = ⊤ := by
        refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
        obtain ⟨t, htC, rfl⟩ := Set.Infinite.exists_subset_card_eq hfin n
        have ht : IsPacking t eps s :=
          isPacking_iff_subset_isSeparated.mpr ⟨htC.trans hsub, hsep.mono htC⟩
        change (t.card : WithTop ℕ) ≤ packingNumber eps s
        unfold packingNumber
        exact le_sSup ⟨t, ht, rfl⟩
      rw [htop]
      exact le_top

/-- If `t` is an `eps1`-net and `eps1 ≤ eps2`, then `t` is also an `eps2`-net. -/
lemma IsENet.mono_eps {t : Finset A} {eps1 eps2 : ℝ} {s : Set A}
    (h : IsENet t eps1 s) (heps : eps1 ≤ eps2) : IsENet t eps2 s := by
  intro x hx
  obtain ⟨y, hy_mem, hy_dist⟩ := mem_iUnion₂.mp (h hx)
  exact mem_iUnion₂.mpr ⟨y, hy_mem, closedBall_subset_closedBall heps hy_dist⟩

/-- Covering number is anti-monotone in epsilon: larger epsilon means smaller covering number. -/
lemma coveringNumber_anti_eps {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2) : coveringNumber eps2 s ≤ coveringNumber eps1 s := by
  unfold coveringNumber
  apply sInf_le_sInf
  intro n hn
  obtain ⟨t, ht_net, ht_card⟩ := hn
  exact ⟨t, ht_net.mono_eps heps, ht_card⟩

/-- Covering number is monotone in the set: larger set means larger covering number. -/
lemma coveringNumber_mono_set {eps : ℝ} {s t : Set A}
    (h : s ⊆ t) : coveringNumber eps s ≤ coveringNumber eps t := by
  unfold coveringNumber
  apply sInf_le_sInf
  intro n hn
  obtain ⟨net, hnet, hcard⟩ := hn
  exact ⟨net, fun x hx => hnet (h hx), hcard⟩

/-- A singleton has covering number at most 1. -/
lemma coveringNumber_singleton {a : A} {eps : ℝ} (heps : 0 ≤ eps) :
    coveringNumber eps {a} ≤ 1 := by
  have hnet : IsENet {a} eps {a} := by
    intro x hx
    rw [mem_singleton_iff] at hx
    rw [hx]
    exact mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self a, mem_closedBall_self heps⟩
  simpa [Finset.card_singleton] using coveringNumber_le_card hnet

/-!
## Properties relating covering and packing numbers
-/

/-- At a nonnegative radius, `t` covers `s` if every point of `s` outside `t` is within
`eps` of a center in `t`. This is the domination condition of a maximal packing. -/
lemma isENet_of_maximal {t : Finset A} {eps : ℝ} {s : Set A}
    (heps : 0 ≤ eps)
    (hmax : ∀ a ∈ s, a ∉ t → ∃ x ∈ t, dist a x ≤ eps) :
    IsENet t eps s := by
  intro a ha
  by_cases hat : a ∈ t
  · exact mem_iUnion₂.mpr ⟨a, hat, mem_closedBall_self heps⟩
  · obtain ⟨x, hx_mem, hx_dist⟩ := hmax a ha hat
    exact mem_iUnion₂.mpr ⟨x, hx_mem, mem_closedBall.mpr hx_dist⟩

/-!
## Covering numbers for totally bounded sets
-/

/-- For a totally bounded set, the covering number is finite for any positive epsilon. -/
lemma coveringNumber_lt_top_of_totallyBounded {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    coveringNumber eps s < ⊤ := by
  -- TotallyBounded gives us a finite cover by open balls
  obtain ⟨t, ht_sub, ht_finite, ht_cover⟩ := finite_approx_of_totallyBounded hs eps heps
  -- Convert to a Finset
  let t' : Finset A := ht_finite.toFinset
  -- The open ball cover implies a closed ball cover (with same radius)
  have hnet : IsENet t' eps s := by
    intro x hx
    have hx_cover := ht_cover hx
    rw [Set.mem_iUnion₂] at hx_cover
    obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
    refine mem_iUnion₂.mpr ⟨y, ?_, mem_closedBall.mpr (le_of_lt (mem_ball.mp hy_ball))⟩
    exact ht_finite.mem_toFinset.mpr hy_mem
  calc coveringNumber eps s ≤ (t'.card : WithTop ℕ) := coveringNumber_le_card hnet
    _ < ⊤ := WithTop.coe_lt_top t'.card

/-- At positive radius, a totally bounded set has a finite net with centers in the set. -/
lemma exists_finset_isENet_subset_of_totallyBounded {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset A, IsENet t eps s ∧ (t : Set A) ⊆ s := by
  obtain ⟨t, ht_sub, ht_finite, ht_cover⟩ := finite_approx_of_totallyBounded hs eps heps
  let t' : Finset A := ht_finite.toFinset
  refine ⟨t', ?_, ?_⟩
  · -- IsENet property
    intro x hx
    have hx_cover := ht_cover hx
    rw [Set.mem_iUnion₂] at hx_cover
    obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
    refine mem_iUnion₂.mpr ⟨y, ?_, mem_closedBall.mpr (le_of_lt (mem_ball.mp hy_ball))⟩
    exact ht_finite.mem_toFinset.mpr hy_mem
  · -- Subset property
    intro x hx
    simp only [Finset.mem_coe] at hx
    exact ht_sub (ht_finite.mem_toFinset.mp hx)

/-- At positive radius, a totally bounded set has a finite net. -/
lemma exists_finset_isENet_of_totallyBounded {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset A, IsENet t eps s :=
  (exists_finset_isENet_subset_of_totallyBounded heps hs).imp fun _ h => h.1

/-- At positive radius, a totally bounded set has a finite net whose cardinality
equals the external covering number. -/
lemma exists_optimal_enet {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = coveringNumber eps s := by
  -- The set of cardinalities of eps-nets is nonempty
  have hne_set : {n : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = n}.Nonempty := by
    obtain ⟨t, ht⟩ := exists_finset_isENet_of_totallyBounded heps hs
    exact ⟨t.card, t, ht, rfl⟩
  exact csInf_mem hne_set

/-- At positive radius, a totally bounded set has an optimal net whose cardinality
equals the natural value of its external covering number. -/
lemma exists_optimal_enet_nat {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset A, IsENet t eps s ∧ (t.card : ℕ) = (coveringNumber eps s).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps hs)) := by
  obtain ⟨t, ht_net, ht_card⟩ := exists_optimal_enet heps hs
  exact ⟨t, ht_net, WithTop.coe_injective (ht_card.trans (WithTop.coe_untop _ _).symm)⟩

/-- An eps-net inside s can be constructed from an (eps/2)-net by projecting points to s.
    For any (eps/2)-net t (possibly outside s), we project each point x ∈ t to some
    representative f(x) ∈ s ∩ closedBall(x, eps/2). The image f(t) is an eps-net for s
    contained in s (by triangle inequality: eps/2 + eps/2 = eps), with |f(t)| ≤ |t|. -/
lemma exists_enet_subset_from_half {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) (hsne : s.Nonempty) :
    ∃ t : Finset A, IsENet t eps s ∧ (t : Set A) ⊆ s ∧
      (t.card : WithTop ℕ) ≤ coveringNumber (eps / 2) s := by
  have heps2 : 0 < eps / 2 := by linarith
  -- Get an optimal (eps/2)-net (which may have points outside s)
  obtain ⟨net, hnet_isNet, hnet_card⟩ := exists_optimal_enet heps2 hs
  -- hnet_card : net.card = coveringNumber(eps/2, s)
  obtain ⟨s₀, hs₀⟩ := hsne
  -- Define the projection: for x, if closedBall(x, eps/2) ∩ s is nonempty, pick an element
  -- Otherwise use s₀ (this case won't affect the covering property)
  let proj : A → A := fun x =>
    if h : (s ∩ closedBall x (eps / 2)).Nonempty then h.some else s₀
  -- Project the net to s
  let t' := net.image proj
  refine ⟨t', ?_, ?_, ?_⟩
  -- 1. t' is an eps-net for s
  · intro y hy
    -- y ∈ s, so by hnet_isNet, ∃ x ∈ net with y ∈ closedBall(x, eps/2)
    have hy_covered := hnet_isNet hy
    rw [mem_iUnion₂] at hy_covered
    obtain ⟨x, hx_mem, hy_ball⟩ := hy_covered
    have hdist_yx : dist y x ≤ eps / 2 := mem_closedBall.mp hy_ball
    -- proj x is in s ∩ closedBall(x, eps/2)
    have hproj_spec : (s ∩ closedBall x (eps / 2)).Nonempty := ⟨y, hy, hy_ball⟩
    have hproj_in : proj x ∈ s ∩ closedBall x (eps / 2) := by
      simp only [proj, dite_eq_left hproj_spec]
      exact hproj_spec.some_mem
    have hdist_proj_x : dist (proj x) x ≤ eps / 2 := mem_closedBall.mp hproj_in.2
    -- By triangle inequality: dist(y, proj x) ≤ dist(y, x) + dist(x, proj x) ≤ eps
    have hdist_y_proj : dist y (proj x) ≤ eps := by
      calc dist y (proj x) ≤ dist y x + dist x (proj x) := dist_triangle y x (proj x)
        _ ≤ eps / 2 + eps / 2 := add_le_add hdist_yx (by rw [dist_comm]; exact hdist_proj_x)
        _ = eps := by ring
    have hproj_in_t' : proj x ∈ t' := Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩
    exact mem_iUnion₂.mpr ⟨proj x, hproj_in_t', mem_closedBall.mpr hdist_y_proj⟩
  -- 2. t' ⊆ s
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨x, _, rfl⟩ := hz
    by_cases h : (s ∩ closedBall x (eps / 2)).Nonempty
    · simp only [proj, dite_eq_left h]; exact h.some_mem.1
    · simp only [proj, dite_eq_right h]; exact hs₀
  -- 3. |t'| ≤ coveringNumber(eps/2, s)
  · have h_card_le : t'.card ≤ net.card := Finset.card_image_le
    calc (t'.card : WithTop ℕ) ≤ net.card := by exact_mod_cast h_card_le
      _ = coveringNumber (eps / 2) s := hnet_card

/-- At positive radius, the external covering number of a nonempty totally bounded set is positive. -/
lemma coveringNumber_pos_of_nonempty_totallyBounded {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) (hne : s.Nonempty) :
    0 < coveringNumber eps s := by
  have hfin : coveringNumber eps s < ⊤ := coveringNumber_lt_top_of_totallyBounded heps hs
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hfin)
  have hcoe : coveringNumber eps s = (n : WithTop ℕ) := hn.symm
  rw [hcoe]
  by_contra h
  simp only [not_lt, nonpos_iff_eq_zero] at h
  have hzero : coveringNumber eps s = 0 := hcoe.trans h
  unfold coveringNumber at hzero
  have hmem : (0 : WithTop ℕ) ∈ {n : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = n} := by
    have hne_set : {n : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop ℕ) = n}.Nonempty := by
      obtain ⟨t, ht⟩ := exists_finset_isENet_of_totallyBounded heps hs
      exact ⟨t.card, t, ht, rfl⟩
    have hsInf := csInf_mem hne_set
    rwa [← hzero]
  obtain ⟨t, ht_net, ht_card⟩ := hmem
  have ht_card' : t.card = 0 := by simpa using ht_card
  rw [Finset.card_eq_zero] at ht_card'
  obtain ⟨x, hx⟩ := hne
  have := ht_net hx
  rw [ht_card'] at this
  simp at this

/-- A strictly separated subset of a totally bounded set is finite when the separation radius
is positive. -/
lemma separated_finite_of_totallyBounded {E : Type*} [PseudoMetricSpace E]
    {s : Set E} {eps : ℝ} (heps : 0 < eps) (hs : TotallyBounded s)
    {t : Set E} (ht_sub : t ⊆ s) (ht_sep : t.Pairwise (fun x y => eps < dist x y)) :
    t.Finite := by
  let r : ℝ≥0 := ⟨eps, heps.le⟩
  have hr : r ≠ 0 := ne_of_gt heps
  have hsep : Metric.IsSeparated (r : ℝ≥0∞) t :=
    Metric.isSeparated_iff_pairwise_dist.mpr ht_sep
  exact Set.encard_ne_top_iff.mp <|
    ne_top_of_le_ne_top (Metric.packingNumber_ne_top_of_totallyBounded hr hs)
      (hsep.encard_le_packingNumber ht_sub)

/-- A totally bounded set has a finite packing at positive radius such that every
point outside the packing is within that radius of one of its centers. -/
lemma exists_maximal_packing {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (eps : ℝ) (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset E, IsPacking t eps s ∧
      (∀ x ∈ s, x ∉ t → ∃ y ∈ t, dist x y ≤ eps) := by
  let r : ℝ≥0 := ⟨eps, heps.le⟩
  have hr : r ≠ 0 := ne_of_gt heps
  obtain ⟨t, hsub, hsep, hcover, _⟩ := Metric.exists_finset_isSeparated_isCover hr hs
  exact ⟨t, isPacking_iff_subset_isSeparated.mpr ⟨hsub, hsep⟩,
    fun x hx _ => Metric.isCover_iff_forall_exists_dist.mp hcover x hx⟩

end

/-!
## Covering Numbers Under Lipschitz Maps

If f : A → B is an L-Lipschitz surjection onto f(S), then any ε-net for S
induces an ε·L-net for f(S). This gives: N(ε·L, f(S)) ≤ N(ε, S).
-/

section LipschitzImage

variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- An ε-net for a set S induces an ε·L-net for the image f(S) under an L-Lipschitz map. -/
lemma IsENet.image_of_lipschitz [DecidableEq B] {L : ℝ} (hL : 0 ≤ L) {f : A → B}
    (hf : ∀ x y : A, dist (f x) (f y) ≤ L * dist x y)
    {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) :
    IsENet (t.image f) (L * eps) (f '' s) := by
  intro y hy
  rw [Set.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx_cover := hnet hx
  rw [Set.mem_iUnion₂] at hx_cover
  obtain ⟨z, hz_mem, hx_ball⟩ := hx_cover
  rw [Set.mem_iUnion₂]
  refine ⟨f z, Finset.mem_image.mpr ⟨z, hz_mem, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall] at hx_ball ⊢
  calc dist (f x) (f z) ≤ L * dist x z := hf x z
    _ ≤ L * eps := mul_le_mul_of_nonneg_left hx_ball hL

/-- Covering number of a Lipschitz image: N(L·ε, f(S)) ≤ N(ε, S). -/
lemma coveringNumber_image_le_of_lipschitz [DecidableEq B] {L : ℝ} (hL : 0 < L) {f : A → B}
    (hf : ∀ x y : A, dist (f x) (f y) ≤ L * dist x y)
    {eps : ℝ} {s : Set A} :
    coveringNumber (L * eps) (f '' s) ≤ coveringNumber eps s := by
  -- If coveringNumber eps s = ⊤, the inequality is trivial
  by_cases h : coveringNumber eps s = ⊤
  · simp [h]
  -- Otherwise, there exists a finite ε-net for s
  · push Not at h
    -- Extract the covering number as a natural number
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    -- The set of ε-net sizes is nonempty (since coveringNumber < ⊤)
    have hne : {m : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ ↑t.card = m}.Nonempty := by
      by_contra hemp
      have hemp' : {m : WithTop ℕ | ∃ t : Finset A, IsENet t eps s ∧ ↑t.card = m} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hemp
      have : coveringNumber eps s = ⊤ := by
        unfold coveringNumber
        simp only [hemp', WithTop.sInf_empty]
      exact h this
    -- Get a finite ε-net achieving the infimum
    have hmem := csInf_mem hne
    obtain ⟨t, ht_net, ht_card⟩ := hmem
    have hnet_image := IsENet.image_of_lipschitz (le_of_lt hL) hf ht_net
    have hcard_le : (t.image f).card ≤ t.card := Finset.card_image_le
    calc coveringNumber (L * eps) (f '' s)
      _ ≤ (t.image f).card := coveringNumber_le_card hnet_image
      _ ≤ t.card := by exact_mod_cast hcard_le
      _ = coveringNumber eps s := ht_card

/-- An equivalence scaling all distances by a positive factor `c` preserves external
covering numbers when the radius is scaled by `c`. -/
theorem coveringNumber_image_eq_of_dist_mul (e : A ≃ B) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ x y : A, dist (e x) (e y) = c * dist x y) (s : ℝ) (S : Set A) :
    coveringNumber (c * s) (e '' S) = coveringNumber s S := by
  classical
  apply le_antisymm
  · exact coveringNumber_image_le_of_lipschitz hc (fun x y => (hdist x y).le)
  · have hsymm (x y : B) : dist (e.symm x) (e.symm y) = c⁻¹ * dist x y := by
      conv_rhs =>
        rw [← e.apply_symm_apply x, ← e.apply_symm_apply y,
          hdist, inv_mul_cancel_left₀ hc.ne']
    have h := coveringNumber_image_le_of_lipschitz (inv_pos.mpr hc)
      (fun x y => (hsymm x y).le) (eps := c * s) (s := e '' S)
    rwa [inv_mul_cancel_left₀ hc.ne', e.symm_image_image] at h

/-- For a 1-Lipschitz map, covering number of image ≤ covering number of preimage. -/
lemma coveringNumber_image_le_of_nonexpansive [DecidableEq B] {f : A → B}
    (hf : ∀ x y : A, dist (f x) (f y) ≤ dist x y)
    {eps : ℝ} {s : Set A} :
    coveringNumber eps (f '' s) ≤ coveringNumber eps s := by
  have h1 : ∀ x y : A, dist (f x) (f y) ≤ 1 * dist x y := fun x y => by simpa using hf x y
  have h := coveringNumber_image_le_of_lipschitz one_pos h1 (eps := eps) (s := s)
  simp only [one_mul] at h
  exact h

/-- Covering number is preserved under isometric bijections -/
theorem coveringNumber_image_of_isometry {f : A → B} (hf : Isometry f) (hbij : Function.Bijective f)
    {eps : ℝ} (s : Set A) :
    coveringNumber eps (f '' s) = coveringNumber eps s := by
  classical
  apply le_antisymm
  · -- Forward: coveringNumber (f '' s) ≤ coveringNumber s
    have h1Lip : ∀ x y : A, dist (f x) (f y) ≤ dist x y := fun x y => by
      rw [hf.dist_eq]
    exact coveringNumber_image_le_of_nonexpansive h1Lip
  · -- Backward: coveringNumber s ≤ coveringNumber (f '' s)
    by_cases hcover : coveringNumber eps (f '' s) = ⊤
    · simp [hcover]
    push Not at hcover
    have hne : {m : WithTop ℕ | ∃ t : Finset B, IsENet t eps (f '' s) ∧ (t.card : WithTop ℕ) = m}.Nonempty := by
      by_contra hemp
      have : coveringNumber eps (f '' s) = ⊤ := by
        unfold coveringNumber
        simp only [Set.not_nonempty_iff_eq_empty.mp hemp, WithTop.sInf_empty]
      exact hcover this
    have hmem := csInf_mem hne
    obtain ⟨t, ht_net, ht_card⟩ := hmem
    obtain ⟨g, hfg⟩ := hbij.2.hasRightInverse
    let t' : Finset A := t.image g
    have ht'_net : IsENet t' eps s := by
      intro x hx
      have hfx : f x ∈ f '' s := Set.mem_image_of_mem f hx
      have hcover_fx := ht_net hfx
      rw [Set.mem_iUnion₂] at hcover_fx ⊢
      obtain ⟨y, hy_mem, hfx_ball⟩ := hcover_fx
      refine ⟨g y, Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall] at hfx_ball ⊢
      calc dist x (g y) = dist (f x) (f (g y)) := (hf.dist_eq x (g y)).symm
        _ = dist (f x) y := by rw [hfg y]
        _ ≤ eps := hfx_ball
    calc coveringNumber eps s ≤ t'.card := coveringNumber_le_card ht'_net
      _ ≤ t.card := by exact_mod_cast Finset.card_image_le
      _ = coveringNumber eps (f '' s) := ht_card

end LipschitzImage

/-- If a finite centered `δ`-net of `T` exists, one attains `subsetENetCard T δ`. -/
lemma exists_subsetENet_ncard_eq {α : Type*} [PseudoMetricSpace α] {T : Set α} {δ : ℝ} (h : ∃ u : Set α, u.Finite ∧ IsSubsetENet T u δ) :
  ∃ u : Set α, u.Finite ∧ IsSubsetENet T u δ ∧ u.ncard = subsetENetCard T δ := by
    obtain ⟨ u, hu ⟩ := Nat.sInf_mem
      (show Set.Nonempty { n : ℕ | ∃ u : Finset α, IsSubsetENet T u δ ∧ u.card = n } from by
        rcases h with ⟨u, hu_finite, hu_cover⟩
        rcases hu_finite.exists_finset_coe with ⟨u', rfl⟩
        exact ⟨_, ⟨u', hu_cover, rfl⟩⟩)
    refine ⟨u, u.finite_toSet, hu.1, ?_⟩
    simpa [subsetENetCard] using hu.2

/-- If `u` is a centered `δ`-net, it is also a centered `δ'`-net for `δ ≤ δ'`. -/
lemma IsSubsetENet.mono_radius {α : Type*} [PseudoMetricSpace α] {T : Set α} {u : Set α} {δ δ' : ℝ} (h : δ ≤ δ') (hu : IsSubsetENet T u δ) :
  IsSubsetENet T u δ' := by
    obtain ⟨hfin, hnet⟩ := hu.2
    exact ⟨hu.1, hfin, hnet.mono_eps h⟩

/-- If a finite centered net exists for the smaller radius, `subsetENetCard` is non-increasing. -/
lemma subsetENetCard_le_of_le {α : Type*} [PseudoMetricSpace α] {T : Set α} {δ δ' : ℝ} (h : δ ≤ δ') (h_ex : ∃ u : Set α, IsSubsetENet T u δ ∧ u.Finite) :
  subsetENetCard T δ' ≤ subsetENetCard T δ := by

    set S := fun r => {n : ℕ | ∃ u : Finset α, IsSubsetENet T u r ∧ u.card = n} with hS_def
    have hS_nonempty : S δ ≠ ∅ := by
      rcases h_ex with ⟨ u, hu₁, hu₂ ⟩ ; exact Set.Nonempty.ne_empty ⟨ _, ⟨ hu₂.toFinset, by simpa using hu₁, rfl ⟩ ⟩ ;
    refine' le_csInf _ _;
    · exact Set.nonempty_iff_ne_empty.2 hS_nonempty;
    · rintro n ⟨ u, hu, rfl ⟩;
      exact Nat.sInf_le ⟨ u, IsSubsetENet.mono_radius h hu, rfl ⟩

/-- If finite centered nets exist at every positive radius, their minimum
cardinality is antitone on `(0, D]`. -/
lemma subsetENetCard_antitoneOn_Ioc {α : Type*} [PseudoMetricSpace α] {T : Set α} {D : ℝ}
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε) :
  AntitoneOn (fun δ => subsetENetCard T δ) (Set.Ioc 0 D) := by
    intro δ hδ δ' hδ' hδδ'';
    obtain ⟨ u, hu, hu' ⟩ := h_finite_cov δ hδ.1;
    convert subsetENetCard_le_of_le hδδ'' ⟨ u, hu', hu ⟩ using 1

/-- For a nonempty totally bounded set, the centered covering cardinality at positive
radius `ε` is at most the external covering number at radius `ε / 2`. -/
lemma subsetENetCard_le_coveringNumber_half
  {α : Type*} [PseudoMetricSpace α] {T : Set α}
  (hT_totallyBounded : TotallyBounded T) (h_T_nonempty : T.Nonempty)
  {ε : ℝ} (hε : 0 < ε) :
  (subsetENetCard T ε : WithTop ℕ) ≤ _root_.coveringNumber (ε / 2) T := by
  obtain ⟨u, hu_net, hu_subset, hu_card⟩ :=
    exists_enet_subset_from_half hε hT_totallyBounded h_T_nonempty
  have hu_cover : IsSubsetENet T (u : Set α) ε := by
    exact IsSubsetENet.of_exists_dist u.finite_toSet hu_subset
      (fun x hx => by
        have hx_cover := hu_net hx
        rw [Set.mem_iUnion₂] at hx_cover
        obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
        exact ⟨y, hy_mem, Metric.mem_closedBall.mp hy_ball⟩)
  have h_card_le : subsetENetCard T ε ≤ u.card := by
    unfold subsetENetCard
    exact Nat.sInf_le ⟨u, hu_cover, rfl⟩
  exact le_trans (by exact_mod_cast h_card_le) hu_card
