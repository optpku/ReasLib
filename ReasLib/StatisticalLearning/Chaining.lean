/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.CoveringNumber
import ReasLib.Analysis.Metric.FiniteProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith

/-!
# Chaining Infrastructure

This file provides the chaining infrastructure needed for Dudley's entropy integral bound.
The key idea is to approximate points using a hierarchy of epsilon-nets at dyadic scales.

-/

open Set Metric Real
open scoped BigOperators

noncomputable section

variable {A : Type*} [PseudoMetricSpace A]

/-- The dyadic scale at level k: D * 2^(-k) -/
def dyadicScale (D : ℝ) (k : ℕ) : ℝ := D * (2 : ℝ)^(-(k : ℤ))

/-- A positive initial radius `D` gives a positive dyadic radius at every level. -/
lemma dyadicScale_pos {D : ℝ} (hD : 0 < D) (k : ℕ) : 0 < dyadicScale D k := by
  unfold dyadicScale
  apply mul_pos hD
  apply zpow_pos (by norm_num : (0 : ℝ) < 2)

/-- For positive `D`, the dyadic radius is antitone in the level. -/
lemma dyadicScale_mono {D : ℝ} (hD : 0 < D) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dyadicScale D k₂ ≤ dyadicScale D k₁ := by
  unfold dyadicScale
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [neg_le_neg_iff, Int.ofNat_le]
  exact h

/-- The dyadic radius at level zero is the initial value `D`. -/
lemma dyadicScale_zero (D : ℝ) : dyadicScale D 0 = D := by
  unfold dyadicScale
  simp

/-- The radius at level `k + 1` is half the radius at level `k`. -/
lemma dyadicScale_succ (D : ℝ) (k : ℕ) : dyadicScale D (k + 1) = dyadicScale D k / 2 := by
  unfold dyadicScale
  simp only [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- A hierarchy of epsilon-nets at dyadic scales.
    At each level k, we have an eps_k-net where eps_k = D * 2^(-k). -/
structure DyadicNets (s : Set A) (D : ℝ) where
  /-- The epsilon-net at each level -/
  nets : ℕ → Finset A
  /-- Each net is indeed an epsilon-net at the appropriate scale -/
  isNet : ∀ k, IsENet (nets k) (dyadicScale D k) s
  /-- Each net consists of points in s -/
  nets_subset : ∀ k, (nets k : Set A) ⊆ s

/-- A totally bounded set admits a hierarchy of dyadic nets for every positive initial radius. -/
theorem exists_dyadicNets {s : Set A} (hs : TotallyBounded s) {D : ℝ} (hD : 0 < D) :
    Nonempty (DyadicNets s D) := by
  -- For each k, use exists_finset_isENet_subset_of_totallyBounded
  have h : ∀ k, ∃ t : Finset A, IsENet t (dyadicScale D k) s ∧ (t : Set A) ⊆ s := by
    intro k
    exact exists_finset_isENet_subset_of_totallyBounded (dyadicScale_pos hD k) hs
  -- Use choice to get the nets
  choose nets hnets using h
  exact ⟨⟨nets, fun k => (hnets k).1, fun k => (hnets k).2⟩⟩

/-- For a totally bounded set `s` and positive initial radius `D`, a dyadic net hierarchy
whose level-`k` cardinality is bounded by the finite external covering number of `s` at
the next finer radius `dyadicScale D (k + 1)`. -/
structure GoodDyadicNets (s : Set A) (D : ℝ) (hD : 0 < D) (hs : TotallyBounded s) extends DyadicNets s D where
  /-- Each level-`k` net has cardinality at most the external covering number at level
  `k + 1`, viewed as a natural number. -/
  card_bound : ∀ k, (nets k).card ≤ (coveringNumber (dyadicScale D (k + 1)) s).untop
      (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs))

/-- Construct internal dyadic nets for a nonempty totally bounded set `s` with positive
initial radius `D`. Each net has size at most the external covering number of `s` at
half its radius, which is the radius of the next finer level. -/
def GoodDyadicNets.ofTotallyBounded {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {D : ℝ} (hD : 0 < D) :
    GoodDyadicNets s D hD hs := by
  -- For each k, use exists_enet_subset_from_half with eps = dyadicScale D k
  -- This gives an eps-net inside s with cardinality ≤ coveringNumber(eps/2)
  -- Since eps/2 = dyadicScale D k / 2 = dyadicScale D (k+1), we get the bound
  have h : ∀ k, ∃ t : Finset A, IsENet t (dyadicScale D k) s ∧ (t : Set A) ⊆ s ∧
      (t.card : WithTop ℕ) ≤ coveringNumber (dyadicScale D k / 2) s := by
    intro k
    exact exists_enet_subset_from_half (dyadicScale_pos hD k) hs hsne
  choose nets hnets using h
  -- Convert the cardinality bound from dyadicScale D k / 2 to dyadicScale D (k+1)
  have hcard_bound : ∀ k, (nets k).card ≤ (coveringNumber (dyadicScale D (k + 1)) s).untop
      (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs)) := by
    intro k
    have hbound := (hnets k).2.2
    -- dyadicScale D (k+1) = dyadicScale D k / 2
    rw [← dyadicScale_succ] at hbound
    -- Now hbound : nets k .card ≤ coveringNumber (dyadicScale D (k+1)) s
    have hfin : coveringNumber (dyadicScale D (k + 1)) s < ⊤ :=
      coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 1)) hs
    have hne : coveringNumber (dyadicScale D (k + 1)) s ≠ ⊤ := ne_top_of_lt hfin
    rw [← WithTop.coe_untop _ hne] at hbound
    exact WithTop.coe_le_coe.mp hbound
  exact ⟨⟨nets, fun k => (hnets k).1, fun k => (hnets k).2.1⟩, hcard_bound⟩

/-- A nonempty totally bounded set admits dyadic nets for every positive initial radius,
with each internal net bounded in size by the external covering number at half its radius.
That half radius is the radius of the next level. -/
theorem exists_goodDyadicNets {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {D : ℝ} (hD : 0 < D) :
    Nonempty (GoodDyadicNets s D hD hs) :=
  ⟨GoodDyadicNets.ofTotallyBounded hs hsne hD⟩

/-- For any `x ∈ s` and level `K`, some member of the level-`K` net lies within
distance `dyadicScale D K` of `x`. -/
theorem chaining_approximation {s : Set A} {D : ℝ} (dn : DyadicNets s D) {x : A} (hx : x ∈ s) (K : ℕ) :
    ∃ y ∈ dn.nets K, dist x y ≤ dyadicScale D K :=
  exists_near_in_net (dn.isNet K) hx

/-- If two points approximate the same point within the radii at levels `k` and
`k + 1`, their mutual distance is at most the sum of those radii. -/
theorem telescoping_bound {D : ℝ} (k : ℕ)
    {x y_k : A} (hy_k_near : dist x y_k ≤ dyadicScale D k)
    {y_k1 : A} (hy_k1_near : dist x y_k1 ≤ dyadicScale D (k + 1)) :
    dist y_k y_k1 ≤ dyadicScale D k + dyadicScale D (k + 1) := by
  calc dist y_k y_k1 ≤ dist y_k x + dist x y_k1 := dist_triangle _ _ _
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) := by
        apply add_le_add
        · rw [dist_comm]; exact hy_k_near
        · exact hy_k1_near

/-- Two approximants to the same point at levels `k` and `k + 1` are at most
three halves of the coarser radius apart. -/
theorem telescoping_bound' {D : ℝ} (k : ℕ)
    {x y_k : A} (hy_k_near : dist x y_k ≤ dyadicScale D k)
    {y_k1 : A} (hy_k1_near : dist x y_k1 ≤ dyadicScale D (k + 1)) :
    dist y_k y_k1 ≤ 3 / 2 * dyadicScale D k :=
  calc dist y_k y_k1
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) :=
        telescoping_bound k hy_k_near hy_k1_near
    _ = dyadicScale D k + dyadicScale D k / 2 := by rw [dyadicScale_succ]
    _ = 3 / 2 * dyadicScale D k := by ring

/-!
## Projection Maps for Chaining

For the Dudley chaining argument, we need projection maps that assign each point
to its nearest neighbor in a given net.
-/

/-- If t is an ε-net for s, the nearest point in t to any x ∈ s is within distance ε. -/
lemma dist_nearestInFinset_of_isENet {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) (ht : t.Nonempty)
    {x : A} (hx : x ∈ s) :
    dist x (nearestInFinset t ht x) ≤ eps := by
  obtain ⟨y, hy_mem, hy_dist⟩ := exists_near_in_net hnet hx
  calc dist x (nearestInFinset t ht x)
    _ ≤ dist x y := dist_nearestInFinset_le t ht x y hy_mem
    _ ≤ eps := hy_dist

/-- Projection to the k-th level net of a dyadic net hierarchy. -/
def projectToNet {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) : A :=
  nearestInFinset (dn.nets k) ht x

/-- The projection is in the net. -/
lemma projectToNet_mem {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) :
    projectToNet dn k ht x ∈ dn.nets k :=
  nearestInFinset_mem _ ht x

/-- If x is in the k-th net, distance to projection is 0. -/
lemma dist_projectToNet_eq_zero_of_mem {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) (hx : x ∈ dn.nets k) :
    dist x (projectToNet dn k ht x) = 0 :=
  dist_nearestInFinset_eq_zero_of_mem _ ht x hx

/-- For `x ∈ s`, the distance from `x` to its projection onto the level-`k` net is
at most the level-`k` radius. -/
lemma dist_projectToNet_le {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) {x : A} (hx : x ∈ s) :
    dist x (projectToNet dn k ht x) ≤ dyadicScale D k :=
  dist_nearestInFinset_of_isENet (dn.isNet k) ht hx

/-- The direct projections of `x ∈ s` onto the nets at levels `k` and `k + 1` are
at most three halves of the coarser radius apart. -/
lemma dist_successive_projections {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (htk : (dn.nets k).Nonempty) (htk1 : (dn.nets (k + 1)).Nonempty)
    {x : A} (hx : x ∈ s) :
    dist (projectToNet dn k htk x) (projectToNet dn (k + 1) htk1 x) ≤ 3 / 2 * dyadicScale D k :=
  calc dist (projectToNet dn k htk x) (projectToNet dn (k + 1) htk1 x)
    _ ≤ dist (projectToNet dn k htk x) x + dist x (projectToNet dn (k + 1) htk1 x) :=
        dist_triangle _ _ _
    _ = dist x (projectToNet dn k htk x) + dist x (projectToNet dn (k + 1) htk1 x) := by
        rw [dist_comm (projectToNet dn k htk x) x]
    _ ≤ dyadicScale D k + dyadicScale D (k + 1) :=
        add_le_add (dist_projectToNet_le dn k htk hx) (dist_projectToNet_le dn (k + 1) htk1 hx)
    _ = dyadicScale D k + dyadicScale D k / 2 := by rw [dyadicScale_succ]
    _ = 3 / 2 * dyadicScale D k := by ring

/-- Each level of a dyadic net hierarchy covering a nonempty set is nonempty. -/
lemma dyadicNets_nonempty {s : Set A} (hsne : s.Nonempty) {D : ℝ}
    (dn : DyadicNets s D) (k : ℕ) :
    (dn.nets k).Nonempty := by
  -- Since s is nonempty, any point x ∈ s must be covered by some point in the net
  obtain ⟨x, hx⟩ := hsne
  obtain ⟨y, hy, _⟩ := exists_near_in_net (dn.isNet k) hx
  exact ⟨y, hy⟩

/-!
## Transitive projection for chaining

Direct projections of a point in the covered set onto successive nets have distance at
most three halves of the coarser radius by the triangle inequality.

Transitive projection from the terminal level `K` projects recursively from finer to
coarser nets. When the starting point belongs to the terminal net, each step below
`K` moves a point of the covered set by at most the radius of the coarser net.
-/

/-- With nonempty nets, transitive projection returns `u` at levels `k ≥ K`. At
`k < K`, it projects the level-`(k + 1)` value onto the level-`k` net. -/
def transitiveProj {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (u : A) : A :=
  if h : K ≤ k then u
  else projectToNet dn k (hnet_nonempty k) (transitiveProj dn hnet_nonempty K (k + 1) u)
termination_by K - k

/-- At every level `k ≥ K`, the transitive projection returns the starting point. -/
lemma transitiveProj_of_le {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : K ≤ k) (u : A) :
    transitiveProj dn hnet_nonempty K k u = u := by
  unfold transitiveProj
  simp [hk]

/-- Below `K`, the level-`k` transitive projection is the nearest-point projection of
the level-`(k + 1)` value onto the level-`k` net. -/
lemma transitiveProj_of_lt {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : k < K) (u : A) :
    transitiveProj dn hnet_nonempty K k u =
      projectToNet dn k (hnet_nonempty k) (transitiveProj dn hnet_nonempty K (k + 1) u) := by
  conv_lhs => unfold transitiveProj
  simp [not_le.mpr hk]

/-- Transitive projection at level K is the identity. -/
lemma transitiveProj_self {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K : ℕ) (u : A) :
    transitiveProj dn hnet_nonempty K K u = u :=
  transitiveProj_of_le dn hnet_nonempty K K (le_refl K) u

/-- Transitive projection lands in the appropriate net when k < K. -/
lemma transitiveProj_mem_nets {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : k < K) (u : A) :
    transitiveProj dn hnet_nonempty K k u ∈ dn.nets k := by
  rw [transitiveProj_of_lt dn hnet_nonempty K k hk]
  exact projectToNet_mem dn k (hnet_nonempty k) _

/-- Transitive projection lands in s when u ∈ nets K. -/
lemma transitiveProj_mem_s {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (u : A) (hu : u ∈ dn.nets K) :
    transitiveProj dn hnet_nonempty K k u ∈ s := by
  by_cases hk : K ≤ k
  · rw [transitiveProj_of_le dn hnet_nonempty K k hk]
    exact dn.nets_subset K hu
  · push Not at hk
    exact dn.nets_subset k (transitiveProj_mem_nets dn hnet_nonempty K k hk u)

/-- For a chain starting at `u` in the terminal net at level `K`, the distance between
its values at `k` and `k + 1` with `k < K` is at most `dyadicScale D k`. The finer
value belongs to `s`, so a single projection onto the coarser net gives the bound. -/
lemma dist_transitiveProj_consecutive {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : k < K) (u : A) (hu : u ∈ dn.nets K) :
    dist (transitiveProj dn hnet_nonempty K k u)
         (transitiveProj dn hnet_nonempty K (k + 1) u) ≤ dyadicScale D k := by
  -- Let v = transitiveProj K (k+1) u. We have v ∈ s.
  set v := transitiveProj dn hnet_nonempty K (k + 1) u
  have hv_mem_s : v ∈ s := transitiveProj_mem_s dn hnet_nonempty K (k + 1) u hu
  -- transitiveProj K k u = projectToNet k v
  have heq : transitiveProj dn hnet_nonempty K k u =
      projectToNet dn k (hnet_nonempty k) v := by
    rw [transitiveProj_of_lt dn hnet_nonempty K k hk]
  rw [heq]
  -- Since nets_k is an ε_k-net of s and v ∈ s, we have dist(projectToNet k v, v) ≤ ε_k
  rw [dist_comm]
  exact dist_projectToNet_le dn k (hnet_nonempty k) hv_mem_s

/-- The backward composition of the stage maps `pi_map` from a terminal point `u` at level
`L` to level `k`. At and beyond level `L` it returns `u`. -/
def chainProjection {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) (k : ℕ) : α :=
  if h : L ≤ k then u
  else
    pi_map k (chainProjection L pi_map u (k + 1))
termination_by L - k
decreasing_by
  omega

/-- The projection of u at step L is u itself. -/
lemma chainProjection_eq_self {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) :
  chainProjection L pi_map u L = u := by
    simp [chainProjection]

/-- The projection at step k is the result of applying pi_map to the projection at step k+1. -/
lemma chainProjection_step {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) (k : ℕ) (hk : k < L) :
  chainProjection L pi_map u k = pi_map k (chainProjection L pi_map u (k + 1)) := by
    rw [chainProjection]
    split_ifs with h
    · exact False.elim (Nat.not_le_of_lt hk h)
    · rfl

/-- The backward projection lies in the set at its level if the terminal point lies in
`U L` and each stage map takes `U (k + 1)` into `U k`. -/
lemma chainProjection_mem {α : Type*} {U : ℕ → Set α} (L : ℕ) (pi_map : ℕ → α → α) (u : α)
  (hu : u ∈ U L)
  (h_map : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  (k : ℕ) (hk : k ≤ L) :
  chainProjection L pi_map u k ∈ U k := by

    induction' h : L - k with m ih generalizing k u;
    · have hk_eq : k = L := by omega
      subst hk_eq
      simpa [chainProjection] using hu
    · rw [ Nat.sub_eq_iff_eq_add ] at h <;> try linarith;
      convert h_map k ( by linarith ) _ ( ih u hu ( k + 1 ) ( by linarith ) ( by omega ) ) using 1;
      exact chainProjection_step L pi_map u k ( by linarith )

end
