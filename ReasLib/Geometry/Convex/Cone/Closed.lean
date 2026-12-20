/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Analysis.Convex.PositiveCone.ConvexHull
public import ReasLib.Geometry.Convex.Cone.Caratheodory
public import ReasLib.Geometry.Convex.Cone.Hull
public import ReasLib.Geometry.Convex.Cone.PositiveSpan
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Closedness of real cone hulls

A finitely generated pointed cone is closed in a Hausdorff real topological vector
space. The proof writes the hull as a finite union of cones on linearly independent
subfamilies, each a closed image of a nonnegative orthant. The file also identifies
this hull with the closed conical hull of the convex hull of the generators and zero.

In a real normed space, the pointed cone hull of a compact convex set avoiding zero
is closed. Ray recession directions of a nonempty set belong to the closure of its
convex cone hull, which also contains zero.
-/

@[expose] public section
noncomputable section
open Set Finset
open scoped BigOperators

private lemma nonnegative_coefficients_image {κ E:Type*} [Fintype κ]
    [AddCommGroup E] [Module ℝ E] (V:κ→E) :
    (Fintype.linearCombination ℝ V) '' Ici (0:κ→ℝ) =
      (PointedCone.hull ℝ (Set.range V):Set E) := by
  ext y
  change y∈(Fintype.linearCombination ℝ V) '' Ici (0:κ→ℝ) ↔
    y∈Submodule.span {r:ℝ // 0≤r} (Set.range V)
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨fun i=>(⟨c i,hc i⟩:{r:ℝ // 0≤r}),rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i=>(c i:ℝ),fun i=>(c i).property,rfl⟩

private lemma isClosed_hull_range_of_linearIndependent {κ E:Type*} [Fintype κ]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (V:κ→E) (hi:LinearIndependent ℝ V) :
    IsClosed (PointedCone.hull ℝ (Set.range V):Set E) := by
  rw [←nonnegative_coefficients_image V]
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)).isClosedMap _ isClosed_Ici

/-- The real pointed cone hull of a finite linearly independent family is closed
in a Hausdorff topological vector space. -/
theorem PointedCone.isClosed_hull_finset_image_of_linearIndependent {ι E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [topologicalAddGroup : IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (s : Finset ι) (x : ι → E) (hlin : LinearIndependent ℝ (fun i : s ↦ x i.1)) :
    IsClosed (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) := by
  simpa only [Set.image_eq_range] using!
    isClosed_hull_range_of_linearIndependent (fun i : s ↦ x i.1) hlin

/-- Every finitely generated real pointed cone is closed in a Hausdorff topological
vector space. The ambient space need not be normed, complete, or finite dimensional. -/
theorem PointedCone.isClosed_hull_finset_image {ι E:Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [topologicalAddGroup : IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (s:Finset ι) (V:ι→E) :
    IsClosed (PointedCone.hull ℝ (V '' (s:Set ι)):Set E) := by
  classical
  let I : Finset (Finset ι) := s.powerset.filter (fun τ:Finset ι=>LinearIndependent ℝ (fun i:τ=>V i))
  have hu : (PointedCone.hull ℝ (V '' (s:Set ι)):Set E) =
      ⋃τ∈I,(PointedCone.hull ℝ (V '' (τ:Set ι)):Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨τ,hτ,hxτ,hi,hmin⟩ := PointedCone.exists_minimal_linearIndependent s V hx
      exact mem_iUnion.mpr ⟨τ,mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hτ,hi⟩,hxτ⟩⟩
    · intro hx
      obtain ⟨τ,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hτ,hxτ⟩ := mem_iUnion.mp hx
      have hs : (τ:Set ι)⊆(s:Set ι) := mem_powerset.mp (mem_filter.mp hτ).1
      exact Submodule.span_mono (Set.image_mono hs) hxτ
  rw [hu]
  apply isClosed_biUnion_finset
  intro τ hτ
  have hi : LinearIndependent ℝ (fun i:τ=>V i) := (mem_filter.mp hτ).2
  exact PointedCone.isClosed_hull_finset_image_of_linearIndependent τ V hi

section

variable {ι E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [T2Space E] [ContinuousAdd E] [ContinuousConstSMul ℝ E] [ContinuousSMul ℝ E]

/-- The pointed cone hull of a finite real generating family is the carrier of the
closure of the convex cone hull of the family with the origin adjoined. -/
theorem PointedCone.hull_finset_image_eq_closure_convexConeHull_union_zero
    (s : Finset ι) (x : ι → E) :
    (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) =
      ((ConvexCone.hull ℝ (x '' (s : Set ι) ∪ ({0} : Set E))).closure : Set E) := by
  have hclosed := PointedCone.isClosed_hull_finset_image
    (topologicalAddGroup := {
      toContinuousAdd := inferInstance
      toContinuousNeg := ContinuousNeg.of_continuousConstSMul ℝ E }) s x
  rw [ConvexCone.coe_closure, ← PointedCone.toConvexCone_hull_eq_hull_union_zero]
  exact hclosed.closure_eq.symm

/-- The pointed cone hull of a finite real generating family is the smallest
closed convex cone containing the family and the origin. It equals the closed
conical hull of their convex hull. -/
theorem PointedCone.hull_finset_image_eq_closedConicalHull_convexHull_union_zero
    (s : Finset ι) (x : ι → E) :
    (PointedCone.hull ℝ (x '' (s : Set ι)) : Set E) =
      Set.closedConicalHull (convexHull ℝ (x '' (s : Set ι) ∪ ({0} : Set E))) := by
  rw [Set.closedConicalHull_convexHull_eq_closure_convexConeHull]
  exact PointedCone.hull_finset_image_eq_closure_convexConeHull_union_zero s x

end

namespace PointedCone

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q₁ : Set E}

omit [NormedSpace ℝ E] in
/-- A compact set avoiding the origin has a positive lower norm bound and a positive
upper norm bound. -/
private theorem exists_norm_bounds_of_isCompact_of_zero_not_mem
    (hQ₁_compact : IsCompact Q₁) (hQ₁_zero : (0 : E) ∉ Q₁) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ ∀ x ∈ Q₁, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  -- The minimum norm is positive because `0` is excluded from the compact set.
  obtain ⟨δ, hδpos, hδ⟩ := hQ₁_compact.exists_forall_le' (f := fun x : E => ‖x‖)
    continuous_norm.continuousOn (a := (0 : ℝ)) (by
      intro x hx
      exact norm_pos_iff.mpr (fun hx0 => hQ₁_zero (hx0 ▸ hx)))
  -- Compactness also gives a uniform upper norm bound.
  obtain ⟨R, hRpos, hR⟩ := Bornology.IsBounded.exists_pos_norm_le (s := Q₁) hQ₁_compact.isBounded
  refine ⟨δ, R, hδpos, hRpos, ?_⟩
  intro x hx
  exact ⟨hδ x hx, hR x hx⟩

/-- If the norms of points of `Q₁` are bounded below by `δ > 0`, then a point `z ∈ r • Q₁`
with `r ≥ 0` satisfies `r ≤ ‖z‖ / δ`. -/
private theorem scalar_le_of_mem_smul_of_norm_lower_bound {δ r : ℝ} {z : E}
    (hδpos : 0 < δ) (hδ : ∀ x ∈ Q₁, δ ≤ ‖x‖)
    (hz : z ∈ r • Q₁) (hr : 0 ≤ r) :
    r ≤ ‖z‖ / δ := by
  rcases Set.mem_smul_set.mp hz with ⟨x, hxQ₁, rfl⟩
  -- Compare `1` with `‖x‖ / δ`, then scale the inequality by `r`.
  have hunit : 1 ≤ ‖x‖ / δ := (one_le_div hδpos).2 (hδ x hxQ₁)
  calc
    r = r * 1 := (mul_one r).symm
    _ ≤ r * (‖x‖ / δ) := mul_le_mul_of_nonneg_left hunit hr
    _ = ‖r • x‖ / δ := by rw [norm_smul, Real.norm_of_nonneg hr, mul_div_assoc]

/-- The pointed cone hull of a compact convex subset of a real normed space that
avoids the origin is closed. -/
theorem isClosed_hull_of_isCompact_of_zero_not_mem
    (hQ₁_compact : IsCompact Q₁) (hQ₁_convex : Convex ℝ Q₁) (hQ₁_zero : (0 : E) ∉ Q₁) :
    IsClosed ((hull ℝ Q₁ : PointedCone ℝ E) : Set E) := by
  -- Represent nonzero terms by positive scalar multiples of points of `Q₁`, then
  -- extract a convergent subsequence of the scalar and point parameters.
  refine IsSeqClosed.isClosed ?_
  intro u z huzmem huz
  by_cases hzero_freq : ∃ᶠ n in Filter.atTop, u n = 0
  · -- If zeros occur frequently, the limit must itself be zero.
    have hz_zero_mem : z ∈ ({0} : Set E) := by
      exact isClosed_singleton.mem_of_frequently_of_tendsto
        (hzero_freq.mono fun n hn => by simp [hn]) huz
    have hz0 : z = 0 := by
      simpa using hz_zero_mem
    exact hz0.symm ▸ (hull ℝ Q₁).zero_mem
  · obtain ⟨δ, _, hδpos, _, hnorms⟩ :=
      exists_norm_bounds_of_isCompact_of_zero_not_mem hQ₁_compact hQ₁_zero
    have hnonzero : ∀ᶠ n in Filter.atTop, u n ≠ 0 := by
      exact not_not.mp hzero_freq
    rcases (Filter.eventually_atTop.mp hnonzero) with ⟨N, hN⟩
    let v : ℕ → E := fun n ↦ u (n + N)
    have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds z) := by
      exact (Filter.tendsto_add_atTop_iff_nat N).2 huz
    have hv_nonzero : ∀ n, v n ≠ 0 := by
      intro n
      exact hN (n + N) (Nat.le_add_left N n)
    have hv_repr : ∀ n, ∃ r : ℝ, ∃ x : E, 0 < r ∧ x ∈ Q₁ ∧ r • x = v n := by
      intro n
      rcases (mem_hull_of_convex_iff hQ₁_convex).1 (huzmem (n + N)) with hv0 | hmem
      · exact False.elim (hv_nonzero n hv0)
      · rcases hmem with ⟨r, hr, hmem⟩
        rcases Set.mem_smul_set.mp hmem with ⟨x, hxQ₁, hx⟩
        exact ⟨r, x, hr, hxQ₁, hx⟩
    choose r x hrpos hxQ₁ hrepr using hv_repr
    -- Convergence bounds the represented sequence, hence also the scalar parameters.
    obtain ⟨C, _, hC⟩ := Bornology.IsBounded.exists_pos_norm_le (s := Set.range v)
      (Metric.isBounded_range_of_tendsto v hv_tendsto)
    let K : Set (ℝ × E) := Set.Icc (0 : ℝ) (C / δ) ×ˢ Q₁
    have hK_compact : IsCompact K := isCompact_Icc.prod hQ₁_compact
    have hw_mem : ∀ n, (r n, x n) ∈ K := by
      intro n
      refine ⟨⟨(hrpos n).le, ?_⟩, hxQ₁ n⟩
      have hmem : v n ∈ r n • Q₁ := Set.mem_smul_set.mpr ⟨x n, hxQ₁ n, hrepr n⟩
      have hrle := scalar_le_of_mem_smul_of_norm_lower_bound
        hδpos (fun y hy => (hnorms y hy).1) hmem (hrpos n).le
      exact hrle.trans (div_le_div_of_nonneg_right (hC (v n) ⟨n, rfl⟩) hδpos.le)
    obtain ⟨p, hpK, φ, hφmono, hφtendsto⟩ := hK_compact.tendsto_subseq (fun n => hw_mem n)
    rcases p with ⟨β, y⟩
    -- Extract convergent scalar and point subsequences from the compact parameter space.
    have hφtendsto' :
        Filter.Tendsto ((fun n ↦ (r n, x n)) ∘ φ) Filter.atTop (nhds β ×ˢ nhds y) := by
      simpa [nhds_prod_eq] using hφtendsto
    have hr_tendsto : Filter.Tendsto (fun n ↦ r (φ n)) Filter.atTop (nhds β) := hφtendsto'.fst
    have hx_tendsto : Filter.Tendsto (fun n ↦ x (φ n)) Filter.atTop (nhds y) := hφtendsto'.snd
    have hv_sub_tendsto : Filter.Tendsto (v ∘ φ) Filter.atTop (nhds z) :=
      hv_tendsto.comp hφmono.tendsto_atTop
    have hsmul_tendsto :
        Filter.Tendsto (fun n ↦ r (φ n) • x (φ n)) Filter.atTop (nhds (β • y)) :=
      hr_tendsto.smul hx_tendsto
    have hp_eq_z : β • y = z := by
      exact tendsto_nhds_unique_of_eventuallyEq hsmul_tendsto hv_sub_tendsto
        (Filter.Eventually.of_forall fun n => hrepr (φ n))
    rcases hpK with ⟨hβIcc, hyQ₁⟩
    by_cases hβ0 : β = 0
    · have hz0 : z = 0 := by
        simpa [hβ0] using hp_eq_z.symm
      exact hz0.symm ▸ (hull ℝ Q₁).zero_mem
    · exact (mem_hull_of_convex_iff hQ₁_convex).2 <|
        Or.inr ⟨β, lt_of_le_of_ne hβIcc.1 (Ne.symm hβ0),
          Set.mem_smul_set.mpr ⟨y, hyQ₁, hp_eq_z⟩⟩

end PointedCone

/-- The set of nonnegative linear combinations of a finite linearly independent
family is closed in a Hausdorff real topological vector space. -/
theorem isClosed_nonneg_smul_sum_of_linearIndependent {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (v : ι → E) (hlin : LinearIndependent ℝ v) :
    IsClosed {x : E | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} := by
  have hset : {x : E | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} =
      (PointedCone.hull ℝ (Set.range v) : Set E) := by
    ext x
    exact PointedCone.mem_hull_range_iff_exists_nonneg_sum.symm
  rw [hset]
  exact isClosed_hull_range_of_linearIndependent v hlin

/-- The coordinate cone generated by a finite set is closed. -/
theorem isClosed_coordinateCone_of_finite
    {m : ℕ} {T : Set (Fin m → ℝ)} (hT : T.Finite) :
    IsClosed (cone m T) := by
  classical
  rw [cone_eq_pointedConeHull]
  simpa only [Set.image_id, hT.coe_toFinset] using
    PointedCone.isClosed_hull_finset_image hT.toFinset (id : (Fin m → ℝ) → (Fin m → ℝ))

open scoped Topology

/-- Every recession direction of a nonempty set in a real normed vector space
lies in the closure of its convex-cone hull. -/
lemma Set.rayRecessionCone_subset_closure_convexConeHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC_nonempty : C.Nonempty) :
    Set.rayRecessionCone ℝ C ⊆ closure (ConvexCone.hull ℝ C : Set E) := by
  intro dir hdir
  rcases hC_nonempty with ⟨x0, hx0⟩
  have hlim_coeff :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_smul :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ : ℝ) • x0) Filter.atTop (𝓝 ((0 : ℝ) • x0)) :=
    hlim_coeff.smul_const x0
  have hlim :
      Filter.Tendsto (fun n : ℕ => dir + ((n : ℝ)⁻¹ : ℝ) • x0)
        Filter.atTop (𝓝 dir) := by
    have hlim_const : Filter.Tendsto (fun _ : ℕ => dir) Filter.atTop (𝓝 dir) :=
      tendsto_const_nhds
    have hlim_add := hlim_const.add hlim_smul
    simpa [zero_smul] using hlim_add
  have hmem_event :
      ∀ᶠ n : ℕ in Filter.atTop,
        dir + ((n : ℝ)⁻¹ : ℝ) • x0 ∈ (ConvexCone.hull ℝ C : Set E) := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨1, ?_⟩
    intro n hn
    have hn_nat_pos : 0 < n := Nat.succ_le_iff.mp hn
    have hn_real_pos : 0 < (n : ℝ) := by
      exact_mod_cast hn_nat_pos
    have hn_real_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_real_pos
    have hxn : x0 + (n : ℝ) • dir ∈ C := hdir hx0 (n : ℝ) hn_real_nonneg
    have hxn_hull : x0 + (n : ℝ) • dir ∈ (ConvexCone.hull ℝ C : Set E) :=
      ConvexCone.subset_hull hxn
    have h_inv_pos : 0 < ((n : ℝ)⁻¹ : ℝ) := inv_pos.mpr hn_real_pos
    have hsmul_mem :
        ((n : ℝ)⁻¹ : ℝ) • (x0 + (n : ℝ) • dir) ∈
          (ConvexCone.hull ℝ C : Set E) :=
      (ConvexCone.hull ℝ C).smul_mem h_inv_pos hxn_hull
    have hn_real_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos
    have hrewrite :
        ((n : ℝ)⁻¹ : ℝ) • (x0 + (n : ℝ) • dir) =
          dir + ((n : ℝ)⁻¹ : ℝ) • x0 := by
      calc
        ((n : ℝ)⁻¹ : ℝ) • (x0 + (n : ℝ) • dir)
            = ((n : ℝ)⁻¹ : ℝ) • x0 +
                (((n : ℝ)⁻¹ : ℝ) * (n : ℝ)) • dir := by
                  simp [smul_add, smul_smul]
        _ = ((n : ℝ)⁻¹ : ℝ) • x0 + (1 : ℝ) • dir := by
              simp [hn_real_ne]
        _ = dir + ((n : ℝ)⁻¹ : ℝ) • x0 := by
              simp [add_comm]
    simpa [hrewrite] using hsmul_mem
  exact mem_closure_of_tendsto hlim hmem_event

/-- Adjoining the origin to the convex-cone hull of a nonempty subset of a real
normed space does not change its closure. -/
theorem ConvexCone.closure_insert_zero_hull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : C.Nonempty) :
    closure (insert 0 (ConvexCone.hull ℝ C : Set E)) =
      closure (ConvexCone.hull ℝ C : Set E) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    exact Set.insert_subset_iff.mpr
      ⟨Set.rayRecessionCone_subset_closure_convexConeHull hC Set.zero_mem_rayRecessionCone,
        subset_closure⟩
  · exact closure_mono (Set.subset_insert _ _)
