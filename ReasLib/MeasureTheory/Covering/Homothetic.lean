/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Bases

/-!
# Vitali selection for homothetic copies

Consider a family of translates of positive dilates of a fixed open,
bounded, convex, origin-symmetric set in dimension `d`. When the union
has finite positive Lebesgue measure, for every `ε > 0` there is a finite
pairwise disjoint subfamily with total volume greater than `(1 - ε) / 3^d`
times the volume of the union.

The selection uses containment of intersecting copies with comparable
scales in an enlarged copy. The volume of a translated dilate scales
by the dilation factor to the power `d`.
-/

public section

open scoped BigOperators Pointwise Topology
open MeasureTheory Set

namespace MeasureTheory.Homothetic

/-- An open, bounded, convex subset of `(Fin d → ℝ)`. -/
@[expose] def IsOpenBoundedConvexSet {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  IsOpen C ∧ Bornology.IsBounded C ∧ Convex ℝ C

/-- A family of open, bounded, convex subsets of `(Fin d → ℝ)`. -/
@[expose] def IsOpenBoundedConvexFamily {d : ℕ} (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  ∀ U ∈ 𝒰, IsOpenBoundedConvexSet U

/-- `U` is a positive homothetic copy of `C`. -/
@[expose] def IsPositiveHomotheticCopyOf {d : ℕ} (C U : Set (Fin d → ℝ)) : Prop :=
  ∃ x : Fin d → ℝ, ∃ r : ℝ, 0 < r ∧ U = ({x} : Set (Fin d → ℝ)) + r • C

/-- The family consists of positive homothetic copies of the fixed set `C`. -/
@[expose] def IsPositiveHomotheticCopyFamilyOf {d : ℕ} (C : Set (Fin d → ℝ))
    (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  ∀ U ∈ 𝒰, IsPositiveHomotheticCopyOf C U

/-- `C` is centrally symmetric with respect to the origin. -/
@[expose] def IsOriginSymmetric {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ C → -x ∈ C

/-- The family consists of positive homothetic copies of one fixed open, bounded, convex set. -/
@[expose] def HasCommonHomotheticModel {d : ℕ} (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  ∃ C : Set (Fin d → ℝ),
    IsOpenBoundedConvexSet C ∧ IsPositiveHomotheticCopyFamilyOf C 𝒰

/-- The family consists of positive homothetic copies of one fixed open, bounded, convex,
origin-symmetric set. -/
@[expose] def HasCommonCentrallySymmetricModel {d : ℕ} (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  ∃ C : Set (Fin d → ℝ),
    IsOpenBoundedConvexSet C ∧ IsOriginSymmetric C ∧ IsPositiveHomotheticCopyFamilyOf C 𝒰

/-- `C` is a common open bounded convex model for `𝒰`, but it is not origin-symmetric. -/
@[expose] def IsAsymmetricCommonHomotheticModel {d : ℕ} (C : Set (Fin d → ℝ))
    (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  IsOpenBoundedConvexSet C ∧
    ¬ IsOriginSymmetric C ∧
    IsPositiveHomotheticCopyFamilyOf C 𝒰

/-- The union of the family has finite Lebesgue measure. -/
@[expose] def HasFiniteUnionMeasure {d : ℕ} (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  volume (⋃₀ 𝒰) < ⊤

/-- For every positive ε, some finite disjoint subfamily has total real volume strictly above
`((1 - ε) / 3^d)` times the real volume of the union. -/
@[expose] def HasLargeMeasureSelection {d : ℕ} (𝒰 : Set (Set (Fin d → ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ s : Finset (Set (Fin d → ℝ)),
      (∀ ⦃U : Set (Fin d → ℝ)⦄, U ∈ s → U ∈ 𝒰) ∧
      (∀ ⦃U V : Set (Fin d → ℝ)⦄, U ∈ s → V ∈ s → U ≠ V → Disjoint U V) ∧
      ((1 - ε) / (3 : ℝ) ^ d) * volume.real (⋃₀ 𝒰) < s.sum (fun U ↦ volume.real U)

/-- A nonempty convex origin-symmetric set contains `0`. -/
private lemma zero_mem_of_nonempty_of_convex_of_originSymmetric {d : ℕ}
    {C : Set (Fin d → ℝ)} (hC_convex : Convex ℝ C) (hC_symm : IsOriginSymmetric C)
    (hC_nonempty : C.Nonempty) : (0 : Fin d → ℝ) ∈ C := by
  -- midpoint convexity applied to `x` and `-x` forces the origin into `C`.
  rcases hC_nonempty with ⟨x, hx⟩
  have hneg : -x ∈ C := hC_symm hx
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) ∈ C :=
    hC_convex hx hneg (by positivity) (by positivity) (by norm_num)
  simpa using hmid

/-- Translated dilates have the expected Lebesgue volume. -/
theorem translatedSmul_volume {d : ℕ} {C : Set (Fin d → ℝ)}
    (x : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (({x} : Set (Fin d → ℝ)) + r • C) = ENNReal.ofReal (r ^ d) * volume C := by
  -- translation invariance removes the center, and Haar scaling computes the
  -- remaining positive homothety in `ENNReal`.
  calc
    volume (({x} : Set (Fin d → ℝ)) + r • C)
        = volume (r • C) := by
            have h :=
              measure_preimage_add_right volume x
                ((fun y : Fin d → ℝ ↦ x + y) '' (r • C))
            rw [singleton_add]
            have hpreimage :
                (fun z : Fin d → ℝ ↦ z + x) ⁻¹' ((fun y : Fin d → ℝ ↦ x + y) '' (r • C)) =
                  r • C := by
              ext z
              constructor
              · rintro ⟨y, hy, hyz⟩
                have hz : z = y := by simpa [add_comm] using hyz.symm
                simpa [hz] using hy
              · intro hz
                exact ⟨z, hz, by simp [add_comm]⟩
            calc
              volume ((fun y : Fin d → ℝ ↦ x + y) '' (r • C)) =
                  volume
                    ((fun z : Fin d → ℝ ↦ z + x) ⁻¹' ((fun y : Fin d → ℝ ↦ x + y) '' (r • C))) :=
                    h.symm
              _ = volume (r • C) := by rw [hpreimage]
    _ = ENNReal.ofReal (r ^ d) * volume C := by
      convert Measure.addHaar_smul_of_nonneg volume hr C using 1
      simp

/-- Translated dilates have the expected Lebesgue volume. -/
theorem translatedSmul_volumeReal {d : ℕ} {C : Set (Fin d → ℝ)}
    (_hC_meas : MeasurableSet C) (x : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (({x} : Set (Fin d → ℝ)) + r • C) = r ^ d * volume.real C := by
  -- translation invariance removes the center, then the Haar scaling law handles
  -- the positive homothety factor.
  have hvol : volume (({x} : Set (Fin d → ℝ)) + r • C) =
      ENNReal.ofReal (r ^ d) * volume C :=
    @translatedSmul_volume d C x r hr.le
  rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    measureReal_def]

/-- An open bounded set containing `0` has positive Lebesgue volume. -/
private lemma volumeReal_pos_of_open_of_mem_zero {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_open : IsOpen C) (hC_bounded : Bornology.IsBounded C) (hC_zero : (0 : Fin d → ℝ) ∈ C) :
    0 < volume.real C := by
  -- openness gives positive Haar measure around the interior point `0`, while
  -- boundedness guarantees that the real-valued measure is finite.
  refine ENNReal.toReal_pos (hC_open.measure_pos volume ⟨0, hC_zero⟩).ne' ?_
  exact hC_bounded.measure_lt_top.ne

/-- An open bounded nonempty set has positive Lebesgue volume. -/
private lemma volumeReal_pos_of_open_of_bounded_of_nonempty {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_open : IsOpen C) (hC_bounded : Bornology.IsBounded C) (hC_nonempty : C.Nonempty) :
    0 < volume.real C := by
  -- openness gives positive measure at any interior point, while boundedness keeps
  -- the real-valued measure finite.
  rcases hC_nonempty with ⟨x, hx⟩
  refine ENNReal.toReal_pos (hC_open.measure_pos volume ⟨x, hx⟩).ne' ?_
  exact hC_bounded.measure_lt_top.ne

/-- Differences of two points in a convex origin-symmetric model lie in
the doubled model. -/
private lemma sub_mem_twoSmul_of_mem_model {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_convex : Convex ℝ C) (hC_symm : IsOriginSymmetric C) {a b : Fin d → ℝ}
    (ha : a ∈ C) (hb : b ∈ C) :
    a - b ∈ (2 : ℝ) • C := by
  -- `a - b` is twice the midpoint of `a` and `-b`, and that midpoint lies in `C`.
  have hneg : -b ∈ C := hC_symm hb
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b) ∈ C :=
    hC_convex ha hneg (by positivity) (by positivity) (by norm_num)
  refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b), hmid, ?_⟩
  simp [sub_eq_add_neg, smul_add, smul_smul]

/-- Membership in a translated dilate is equivalent to an explicit
pointwise representation. -/
theorem mem_singleton_add_smul_iff {d : ℕ} {C : Set (Fin d → ℝ)}
    {x z : Fin d → ℝ} {r : ℝ} :
    z ∈ ({x} : Set (Fin d → ℝ)) + r • C ↔ ∃ c ∈ C, z = x + r • c := by
  -- unpack set addition and scalar-action membership once so later geometric
  -- arguments can work directly with points of `C`.
  constructor
  · intro hz
    rcases hz with ⟨u, hu, v, hv, huv⟩
    rcases hu with rfl
    rcases hv with ⟨c, hc, rfl⟩
    exact ⟨c, hc, huv.symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨x, by simp, r • c, ?_, rfl⟩
    exact ⟨c, hc, rfl⟩

/-- A point of the form `b + η • (c - a)` stays inside the enlarged
model copy whenever `a`, `b`, and `c` lie in `C` and `0 ≤ η ≤ τ`. -/
private lemma mem_enlargedModel_of_mem_of_mem_of_mem_of_le {d : ℕ}
    {C : Set (Fin d → ℝ)} (hC_convex : Convex ℝ C) (hC_symm : IsOriginSymmetric C)
    {a b c : Fin d → ℝ} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) {η τ : ℝ}
    (hη : 0 ≤ η) (hητ : η ≤ τ) :
    b + η • (c - a) ∈ (((1 + 2 * τ) : ℝ) • C) := by
  -- the error term `η • (c - a)` lives in a `(2τ)`-dilate of `C`, and convexity
  -- combines this with `b ∈ C` into one `(1 + 2τ)`-dilate.
  have hC_nonempty : C.Nonempty := ⟨b, hb⟩
  have hzero : (0 : Fin d → ℝ) ∈ C :=
    zero_mem_of_nonempty_of_convex_of_originSymmetric hC_convex hC_symm hC_nonempty
  have hb_mem : b ∈ (1 : ℝ) • C := by
    simpa using
      (show (1 : ℝ) • b ∈ (1 : ℝ) • C from Set.smul_mem_smul_set hb)
  have hsub : c - a ∈ (2 : ℝ) • C := sub_mem_twoSmul_of_mem_model hC_convex hC_symm hc ha
  have hscaled :
      η • (c - a) ∈ ((2 * τ) : ℝ) • C := by
    have hτ : 0 ≤ τ := le_trans hη hητ
    by_cases hτ_zero : τ = 0
    · have hη_zero : η = 0 := le_antisymm (by simpa [hτ_zero] using hητ) hη
      subst hτ_zero
      subst hη_zero
      simpa using
        (show (0 : ℝ) • (0 : Fin d → ℝ) ∈ (0 : ℝ) • C from Set.smul_mem_smul_set hzero)
    · rcases hsub with ⟨z, hzC, hzEq⟩
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (by simpa [eq_comm] using hτ_zero)
      have hratio : η / τ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg hη hτ, ?_⟩
        exact (div_le_iff₀ hτ_pos).2 (by simpa using hητ)
      have hz_small : (η / τ) • z ∈ C :=
        hC_convex.smul_mem_of_zero_mem hzero hzC hratio
      have hrewrite : η • (c - a) = (2 * τ : ℝ) • ((η / τ) • z) := by
        calc
          η • (c - a) = η • ((2 : ℝ) • z) := by
            simpa using congrArg (fun t : Fin d → ℝ ↦ η • t) hzEq.symm
          _ = (2 * η : ℝ) • z := by
            rw [smul_smul]
            ring
          _ = ((2 * τ) * (η / τ) : ℝ) • z := by
            congr 1
            field_simp [hτ_zero]
          _ = (2 * τ : ℝ) • ((η / τ) • z) := by rw [smul_smul]
      have : (2 * τ : ℝ) • ((η / τ) • z) ∈ ((2 * τ) : ℝ) • C := smul_mem_smul_set hz_small
      exact hrewrite ▸ this
  have hsum :
      b + η • (c - a) ∈ (1 : ℝ) • C + ((2 * τ) : ℝ) • C := by
    exact ⟨b, hb_mem, η • (c - a), hscaled, rfl⟩
  have hadd :
      ((1 + 2 * τ) : ℝ) • C = (1 : ℝ) • C + ((2 * τ) : ℝ) • C := by
    have htwoτ : 0 ≤ 2 * τ := by nlinarith [hη, hητ]
    simpa using
      (show (((1 : ℝ) + (2 * τ)) • C) = (1 : ℝ) • C + ((2 * τ) : ℝ) • C from
        hC_convex.add_smul (show 0 ≤ (1 : ℝ) by positivity) htwoτ)
  simpa [hadd] using hsum

/-- Overlapping homothetic copies with comparable scales are contained
in a fixed enlargement of the larger copy. -/
theorem subset_enlargedCopy_of_inter_nonempty_of_scale_le {d : ℕ}
    {C : Set (Fin d → ℝ)} (hC_convex : Convex ℝ C) (hC_symm : IsOriginSymmetric C)
    {x y : Fin d → ℝ} {r s τ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hinter : ((({x} : Set (Fin d → ℝ)) + r • C) ∩ (({y} : Set (Fin d → ℝ)) + s • C)).Nonempty)
    (hscale : r ≤ τ * s) :
    (({x} : Set (Fin d → ℝ)) + r • C) ⊆
      ({y} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * s) • C) := by
  -- intersection gives a bridge point `x + r a = y + s b`; after rewriting
  -- `x + r c`, convexity and symmetry package the error term into one `(1 + 2τ)`-dilate of `C`.
  intro u hu
  rcases hinter with ⟨z, hz⟩
  rcases mem_singleton_add_smul_iff.mp hz.1 with ⟨a, ha, hza⟩
  rcases mem_singleton_add_smul_iff.mp hz.2 with ⟨b, hb, hzb⟩
  rcases mem_singleton_add_smul_iff.mp hu with ⟨c, hc, huc⟩
  let η : ℝ := r / s
  have hη : 0 ≤ η := by
    dsimp [η]
    exact div_nonneg hr.le hs.le
  have hητ : η ≤ τ := by
    dsimp [η]
    exact (div_le_iff₀ hs).2 hscale
  have hbridge : x + r • a = y + s • b := by
    rw [← hza, hzb]
  have hsdiv : s • (η • (c - a)) = r • (c - a) := by
    dsimp [η]
    rw [smul_smul]
    congr 1
    field_simp [hs.ne']
  have hu_eq : u = y + s • (b + η • (c - a)) := by
    calc
      u = x + r • c := huc
      _ = (x + r • a) + r • (c - a) := by
        simp [sub_eq_add_neg, smul_add, add_assoc]
      _ = (y + s • b) + r • (c - a) := by rw [hbridge]
      _ = y + s • b + r • (c - a) := by simp [add_assoc]
      _ = y + s • b + s • (η • (c - a)) := by rw [← hsdiv]
      _ = y + s • (b + η • (c - a)) := by
        rw [smul_add]
        simp [add_assoc]
  have hmodel :
      b + η • (c - a) ∈ (((1 + 2 * τ) : ℝ) • C) :=
    mem_enlargedModel_of_mem_of_mem_of_mem_of_le hC_convex hC_symm ha hb hc hη hητ
  refine ⟨y, by simp, s • (b + η • (c - a)), ?_, hu_eq.symm⟩
  simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc, smul_add, smul_sub] using
    (show s • (b + η • (c - a)) ∈ s • (((1 + 2 * τ) : ℝ) • C) from Set.smul_mem_smul_set hmodel)

/-- One can choose an enlargement factor arbitrarily close to `3^d`
from above. -/
private lemma exists_almostThree_enlargementFactor {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε_lt_one : ε < 1) :
    ∃ τ > 1, ((1 + 2 * τ) : ℝ) ^ d < (3 : ℝ) ^ d / (1 - ε) := by
  -- the map `τ ↦ (1 + 2τ)^d` is continuous, so an open upper bound at `τ = 1`
  -- persists for all sufficiently close right-neighbors.
  let rhs : ℝ := (3 : ℝ) ^ d / (1 - ε)
  have hthree_lt_rhs : (3 : ℝ) ^ d < rhs := by
    have hden_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
    refine (lt_div_iff₀ hden_pos).2 ?_
    have hpow_pos : 0 < (3 : ℝ) ^ d := by positivity
    nlinarith
  have hcont : Continuous fun τ : ℝ ↦ ((1 + 2 * τ) : ℝ) ^ d := by
    continuity
  have hEventually :
      ∀ᶠ τ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1), ((1 + 2 * τ) : ℝ) ^ d < rhs := by
    let S : Set ℝ := {τ : ℝ | ((1 + 2 * τ) : ℝ) ^ d < rhs}
    have hS_open : IsOpen S := isOpen_lt hcont continuous_const
    have hS_mem : (1 : ℝ) ∈ S := by
      change ((1 + 2 * (1 : ℝ)) : ℝ) ^ d < rhs
      norm_num
      simpa using hthree_lt_rhs
    exact mem_nhdsWithin_of_mem_nhds (hS_open.mem_nhds hS_mem)
  obtain ⟨τ, hτbound, hτgt⟩ := (hEventually.and self_mem_nhdsWithin).exists
  exact ⟨τ, hτgt, hτbound⟩

/-- A countable pairwise disjoint measurable family with finite union
measure admits a finite subfamily whose measure sum is above any smaller real target. -/
theorem existsFinset_sum_gt_of_lt_volumeReal_sUnion {d : ℕ}
    {u : Set (Set (Fin d → ℝ))} (hu_count : u.Countable) (hu_disj : u.PairwiseDisjoint id)
    (hu_meas : ∀ U ∈ u, MeasurableSet U) (hu_fin : volume (⋃₀ u) < ⊤)
    {c : ℝ} (hc : c < volume.real (⋃₀ u)) :
    ∃ s : Finset (Set (Fin d → ℝ)),
      (s : Set (Set (Fin d → ℝ))) ⊆ u ∧
      (s : Set (Set (Fin d → ℝ))).PairwiseDisjoint id ∧
      c < s.sum (fun U ↦ volume.real U) := by
  classical
  -- exhaust the countable family by finite stages and use continuity from below of
  -- measure to pass from the countable disjoint union to one sufficiently large finite stage.
  let K := hu_count.finiteExhaustion
  have hK_subset (n : ℕ) : K n ⊆ u := by
    intro U hU
    have : U ∈ ⋃ n, K n := mem_iUnion.2 ⟨n, hU⟩
    simpa [K.iUnion_eq] using this
  have hK_union : (⋃ n, ⋃₀ K n) = ⋃₀ u := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.1 hx with ⟨n, hx⟩
      rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
      exact mem_sUnion.2 ⟨U, hK_subset n hU, hxU⟩
    · intro hx
      rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
      have : U ∈ ⋃ n, K n := by simpa [K.iUnion_eq] using hU
      rcases mem_iUnion.1 this with ⟨n, hU_n⟩
      exact mem_iUnion.2 ⟨n, mem_sUnion.2 ⟨U, hU_n, hxU⟩⟩
  have hK_mono : Monotone fun n ↦ ⋃₀ K n := by
    intro m n hmn
    exact sUnion_subset_sUnion (K.mono hmn)
  have hK_tendsto_enn :
      Filter.Tendsto (fun n ↦ volume (⋃₀ K n)) Filter.atTop (nhds (volume (⋃₀ u))) := by
    simpa only [Function.comp_def, hK_union] using
      (tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin d → ℝ))) hK_mono)
  have hK_tendsto :
      Filter.Tendsto (fun n ↦ volume.real (⋃₀ K n)) Filter.atTop (nhds (volume.real (⋃₀ u))) := by
    rw [← ENNReal.tendsto_toReal_iff
      (fun n ↦ ne_top_of_le_ne_top hu_fin.ne (measure_mono (sUnion_subset_sUnion (hK_subset n))))
      hu_fin.ne] at hK_tendsto_enn
    simpa [Measure.real_def] using hK_tendsto_enn
  have hδ : 0 < volume.real (⋃₀ u) - c := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hK_tendsto (volume.real (⋃₀ u) - c) hδ
  have hstage_le : volume.real (⋃₀ K N) ≤ volume.real (⋃₀ u) := by
    exact measureReal_mono (sUnion_subset_sUnion (hK_subset N)) hu_fin.ne
  have hdist : dist (volume.real (⋃₀ u)) (volume.real (⋃₀ K N)) < volume.real (⋃₀ u) - c := by
    simpa [dist_comm] using hN N le_rfl
  have hstage_gt : c < volume.real (⋃₀ K N) := by
    have hdiff :
        volume.real (⋃₀ u) - volume.real (⋃₀ K N) < volume.real (⋃₀ u) - c := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hstage_le)] using hdist
    linarith
  let s : Finset (Set (Fin d → ℝ)) := (K.finite N).toFinset
  have hs_eq : (s : Set (Set (Fin d → ℝ))) = K N := by
    ext U
    simp [s]
  have hs_subset : (s : Set (Set (Fin d → ℝ))) ⊆ u := by
    intro U hU
    exact hK_subset N (by simpa [hs_eq] using hU)
  have hs_disj : (s : Set (Set (Fin d → ℝ))).PairwiseDisjoint id := hu_disj.subset hs_subset
  have hs_mem_fin : ∀ U ∈ s, volume U ≠ ⊤ := by
    intro U hU
    exact ne_top_of_le_ne_top hu_fin.ne
      (measure_mono (subset_sUnion_of_mem (hs_subset (by simpa using hU))))
  have hs_sum :
      volume.real (⋃₀ K N) = s.sum (fun U ↦ volume.real U) := by
    rw [← hs_eq]
    rw [Set.sUnion_eq_biUnion]
    exact measureReal_biUnion_finset hs_disj
      (fun U hU ↦ hu_meas U (hs_subset (by simpa using hU))) hs_mem_fin
  exact ⟨s, hs_subset, hs_disj, by simpa [hs_sum] using hstage_gt⟩

/-- Package the homothetic-copy data on the subtype of actual family
members, so later rewrites no longer depend on explicit membership proofs. -/
private lemma existsSubtypeCopyData {d : ℕ} {C : Set (Fin d → ℝ)}
    {𝒰 : Set (Set (Fin d → ℝ))} (hfamily : IsPositiveHomotheticCopyFamilyOf C 𝒰) :
    ∃ center : {U : Set (Fin d → ℝ) // U ∈ 𝒰} → Fin d → ℝ,
      ∃ scale : {U : Set (Fin d → ℝ) // U ∈ 𝒰} → ℝ,
        (∀ U, 0 < scale U) ∧
        ∀ U, U.1 = ({center U} : Set (Fin d → ℝ)) + scale U • C := by
  classical
  choose center scale hscale hcopy using hfamily
  refine ⟨fun U ↦ center U.1 U.2, fun U ↦ scale U.1 U.2, ?_⟩
  constructor
  · -- the positivity witnesses are inherited pointwise from the family hypothesis.
    intro U
    exact hscale U.1 U.2
  · -- each subtype member keeps the same center/scale decomposition as the
    -- original family member.
    intro U
    exact hcopy U.1 U.2

/-- Vitali's abstract selection theorem yields a countable disjoint
subfamily of the subtype-indexed copy family whose members dominate all family members in real
volume up to the factor `τ ^ d`. -/
private lemma existsCountableDisjointCoveringSubfamily {d : ℕ}
    {C : Set (Fin d → ℝ)} {𝒰 : Set (Set (Fin d → ℝ))}
    (hd : d ≠ 0) (hC_open : IsOpen C) (hC_nonempty : C.Nonempty)
    (hfamily : IsPositiveHomotheticCopyFamilyOf C 𝒰) (h𝒰_fin : volume (⋃₀ 𝒰) < ⊤)
    {τ : ℝ} (hτ : 1 < τ) :
    ∃ u : Set {U : Set (Fin d → ℝ) // U ∈ 𝒰},
      u.PairwiseDisjoint (fun U ↦ U.1) ∧
      u.Countable ∧
      ∀ U : {U : Set (Fin d → ℝ) // U ∈ 𝒰},
        ∃ V ∈ u, (U.1 ∩ V.1).Nonempty ∧ volume.real U.1 ≤ τ ^ d * volume.real V.1 := by
  classical
  let ι := {U : Set (Fin d → ℝ) // U ∈ 𝒰}
  obtain ⟨center, scale, hscale_pos, hcopy_eq⟩ := existsSubtypeCopyData hfamily
  have hmember_nonempty : ∀ U : ι, U.1.Nonempty := by
    -- a positive copy of a nonempty model is nonempty.
    intro U
    rcases hC_nonempty with ⟨c, hc⟩
    rw [hcopy_eq U]
    exact ⟨center U + scale U • c, mem_singleton_add_smul_iff.mpr ⟨c, hc, rfl⟩⟩
  have hmember_open : ∀ U : ι, IsOpen U.1 := by
    -- every family member is a translate of a positive dilate of the open model.
    intro U
    rw [hcopy_eq U, singleton_add]
    exact (Homeomorph.addLeft (center U)).isOpenMap _ (hC_open.smul₀ (hscale_pos U).ne')
  obtain ⟨u, _, hu_disj, hu_cover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun U : ι ↦ U.1) Set.univ (fun U ↦ volume.real U.1) (τ ^ d) (one_lt_pow₀ hτ hd)
      (fun U _ ↦ measureReal_nonneg) (volume.real (⋃₀ 𝒰))
      (fun U _ ↦ measureReal_mono (subset_sUnion_of_mem U.2) h𝒰_fin.ne)
      (fun U _ ↦ hmember_nonempty U)
  have hu_count : u.Countable := by
    -- a pairwise disjoint family of open nonempty subsets of a separable space is
    -- countable.
    exact hu_disj.countable_of_nonempty_interior fun U hU ↦ by
      simpa [hmember_open U, hmember_open U |>.interior_eq] using hmember_nonempty U
  refine ⟨u, hu_disj, hu_count, ?_⟩
  -- the Vitali covering relation is already expressed on the subtype family, so no
  -- further transport is needed here.
  intro U
  exact hu_cover U (by simp)

/-- A subtype-indexed Vitali-selected subfamily controls the whole
union after enlarging each selected copy by the fixed factor `(1 + 2τ)`. -/
private lemma measure_sUnion_le_scaledSelection {d : ℕ}
    {C : Set (Fin d → ℝ)} {𝒰 : Set (Set (Fin d → ℝ))}
    (hd : d ≠ 0) (hC_open : IsOpen C) (hC_bounded : Bornology.IsBounded C)
    (hC_convex : Convex ℝ C) (hC_symm : IsOriginSymmetric C)
    (hC_zero : (0 : Fin d → ℝ) ∈ C)
    (hfamily : IsPositiveHomotheticCopyFamilyOf C 𝒰) (h𝒰_fin : volume (⋃₀ 𝒰) < ⊤)
    {u : Set {U : Set (Fin d → ℝ) // U ∈ 𝒰}} (hu_count : u.Countable)
    (hu_disj : u.PairwiseDisjoint (fun U ↦ U.1)) {τ : ℝ} (hτ : 1 < τ)
    (hcover :
      ∀ U : {U : Set (Fin d → ℝ) // U ∈ 𝒰},
        ∃ V ∈ u, (U.1 ∩ V.1).Nonempty ∧ volume.real U.1 ≤ τ ^ d * volume.real V.1) :
    volume.real (⋃₀ 𝒰) ≤ ((1 + 2 * τ) : ℝ) ^ d * volume.real (⋃₀ (Subtype.val '' u)) := by
  classical
  let ι := {U : Set (Fin d → ℝ) // U ∈ 𝒰}
  obtain ⟨center, scale, hscale_pos, hcopy_eq⟩ := existsSubtypeCopyData hfamily
  have hC_vol_pos : 0 < volume.real C :=
    volumeReal_pos_of_open_of_mem_zero hC_open hC_bounded hC_zero
  have hmember_open : ∀ U : ι, IsOpen U.1 := by
    -- the copy description turns every family member into a translate of an open
    -- positive dilate of `C`.
    intro U
    rw [hcopy_eq U, singleton_add]
    exact (Homeomorph.addLeft (center U)).isOpenMap _ (hC_open.smul₀ (hscale_pos U).ne')
  have hmember_meas : ∀ U : ι, MeasurableSet U.1 := by
    intro U
    exact (hmember_open U).measurableSet
  have hmember_volumeReal : ∀ U : ι, volume.real U.1 = scale U ^ d * volume.real C := by
    -- each family member has the model volume multiplied by the `d`-th power of
    -- its scale.
    intro U
    rw [hcopy_eq U]
    simpa using
      (@translatedSmul_volumeReal d C hC_open.measurableSet (center U) (scale U) (hscale_pos U))
  have hcover_subset :
      ⋃₀ 𝒰 ⊆ ⋃ V : u, ({center V.1} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V.1) • C) := by
    -- every original member intersects a selected one of comparable volume, and
    -- the geometric enlargement lemma upgrades that relation to actual set containment.
    intro x hx
    rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
    rcases hcover ⟨U, hU⟩ with ⟨V, hV, hinter, hvol⟩
    have hτ_nonneg : 0 ≤ τ := le_trans zero_lt_one.le hτ.le
    have hvol' : scale ⟨U, hU⟩ ^ d * volume.real C ≤ τ ^ d * (scale V ^ d * volume.real C) := by
      rw [hmember_volumeReal ⟨U, hU⟩, hmember_volumeReal V] at hvol
      exact hvol
    have hpow_mul :
        scale ⟨U, hU⟩ ^ d * volume.real C ≤ (τ * scale V) ^ d * volume.real C := by
      calc
        scale ⟨U, hU⟩ ^ d * volume.real C ≤ τ ^ d * (scale V ^ d * volume.real C) := hvol'
        _ = (τ ^ d * scale V ^ d) * volume.real C := by ring
        _ = (τ * scale V) ^ d * volume.real C := by rw [mul_pow]
    have hpow_le : scale ⟨U, hU⟩ ^ d ≤ (τ * scale V) ^ d := by
      nlinarith
    have hscale :
        scale ⟨U, hU⟩ ≤ τ * scale V := by
      exact (pow_le_pow_iff_left₀ (hscale_pos ⟨U, hU⟩).le
        (mul_nonneg hτ_nonneg (hscale_pos V).le) hd).mp hpow_le
    have hinter' :
        ((({center ⟨U, hU⟩} : Set (Fin d → ℝ)) + scale ⟨U, hU⟩ • C) ∩
          (({center V} : Set (Fin d → ℝ)) + scale V • C)).Nonempty := by
      rw [hcopy_eq ⟨U, hU⟩, hcopy_eq V] at hinter
      exact hinter
    have hsubset :
        U ⊆ ({center V} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V) • C) := by
      have hsubset' :
          (({center ⟨U, hU⟩} : Set (Fin d → ℝ)) + scale ⟨U, hU⟩ • C) ⊆
            ({center V} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V) • C) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          subset_enlargedCopy_of_inter_nonempty_of_scale_le hC_convex hC_symm
            (hscale_pos ⟨U, hU⟩) (hscale_pos V) hinter' hscale
      intro y hy
      have hU_eq :
          U = ({center ⟨U, hU⟩} : Set (Fin d → ℝ)) + scale ⟨U, hU⟩ • C := hcopy_eq ⟨U, hU⟩
      have hy' := hy
      rw [hU_eq] at hy'
      exact hsubset' hy'
    exact mem_iUnion.2 ⟨⟨V, hV⟩, hsubset hxU⟩
  have himage_union :
      (⋃ V : u, V.1.1) = ⋃₀ (Subtype.val '' u) := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.1 hx with ⟨V, hxV⟩
      exact mem_sUnion.2 ⟨V.1.1, ⟨V.1, V.2, rfl⟩, hxV⟩
    · intro hx
      rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
      rcases hU with ⟨V, hV, rfl⟩
      exact mem_iUnion.2 ⟨⟨V, hV⟩, hxU⟩
  have hsubtype_disj : Pairwise fun V W : u ↦ Disjoint V.1.1 W.1.1 := by
    intro V W hVW
    exact hu_disj V.2 W.2 fun h ↦ hVW (Subtype.ext h)
  have hmeasure_member :
      ∀ V : u,
        volume (({center V.1} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V.1) • C)) =
          ENNReal.ofReal (((1 + 2 * τ : ℝ) ^ d)) * volume V.1.1 := by
    -- enlarging a selected copy multiplies its volume by the fixed factor
    -- `((1 + 2τ) ^ d)`.
    intro V
    have hvolV : volume V.1.1 = ENNReal.ofReal ((scale V.1) ^ d) * volume C := by
      simpa [hcopy_eq V.1] using translatedSmul_volume (center V.1) (hscale_pos V.1).le
    have hfactor_pos : 0 < (1 + 2 * τ : ℝ) := by linarith
    calc
      volume (({center V.1} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V.1) • C))
          = ENNReal.ofReal ((((1 + 2 * τ) * scale V.1) ^ d)) * volume C := by
              simpa using translatedSmul_volume (center V.1)
                (mul_nonneg hfactor_pos.le (hscale_pos V.1).le)
      _ = ENNReal.ofReal ((((1 + 2 * τ : ℝ) ^ d) * ((scale V.1) ^ d))) * volume C := by
            rw [mul_pow]
      _ = ENNReal.ofReal (((1 + 2 * τ : ℝ) ^ d)) *
            (ENNReal.ofReal ((scale V.1) ^ d) * volume C) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((1 + 2 * τ : ℝ) ^ d)), mul_assoc]
      _ = ENNReal.ofReal (((1 + 2 * τ : ℝ) ^ d)) * volume V.1.1 := by
            rw [hvolV]
  have hselected_fin : volume (⋃₀ (Subtype.val '' u)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) h𝒰_fin
    intro x hx
    rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
    rcases hU with ⟨V, hV, rfl⟩
    exact mem_sUnion.2 ⟨V.1, V.2, hxU⟩
  have hmeasure :
      volume (⋃₀ 𝒰) ≤ ENNReal.ofReal (((1 + 2 * τ) : ℝ) ^ d) * volume (⋃₀ (Subtype.val '' u)) := by
    suffices Countable u → _ from this hu_count
    intro hcount
    have hsum_u : ∑' V : u, volume V.1.1 = volume (⋃₀ (Subtype.val '' u)) := by
      have hsum_u' : volume (⋃ V : u, V.1.1) = ∑' V : u, volume V.1.1 := by
        exact measure_iUnion hsubtype_disj (fun V ↦ hmember_meas V.1)
      simpa [himage_union] using hsum_u'.symm
    calc
      volume (⋃₀ 𝒰)
          ≤ volume (⋃ V : u,
              ({center V.1} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V.1) • C)) := by
                exact measure_mono hcover_subset
      _ ≤ ∑' V : u,
            volume (({center V.1} : Set (Fin d → ℝ)) + (((1 + 2 * τ) * scale V.1) • C)) := by
              exact measure_iUnion_le _
      _ = ∑' V : u, ENNReal.ofReal (((1 + 2 * τ : ℝ) ^ d)) * volume V.1.1 := by
            refine tsum_congr hmeasure_member
      _ = ENNReal.ofReal (((1 + 2 * τ : ℝ) ^ d)) * ∑' V : u, volume V.1.1 := by
            rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (((1 + 2 * τ) : ℝ) ^ d) * volume (⋃₀ (Subtype.val '' u)) := by
            rw [hsum_u]
  have hscaled_fin :
      ENNReal.ofReal (((1 + 2 * τ) : ℝ) ^ d) * volume (⋃₀ (Subtype.val '' u)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) hselected_fin.ne
  -- after the ENNReal estimate is proved, convert back to the real-valued volume.
  have hreal := ENNReal.toReal_mono hscaled_fin hmeasure
  calc
    volume.real (⋃₀ 𝒰) ≤
        (ENNReal.ofReal (((1 + 2 * τ) : ℝ) ^ d) * volume (⋃₀ (Subtype.val '' u))).toReal := hreal
    _ = (ENNReal.ofReal (((1 + 2 * τ) : ℝ) ^ d)).toReal * volume.real (⋃₀ (Subtype.val '' u)) := by
          rw [ENNReal.toReal_mul, Measure.real_def]
    _ = ((1 + 2 * τ) : ℝ) ^ d * volume.real (⋃₀ (Subtype.val '' u)) := by
          rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((1 + 2 * τ) : ℝ) ^ d)]

/-- Positive union volume forces the common model to be nonempty. -/
private lemma modelNonempty_of_positiveUnionVolume {d : ℕ} {C : Set (Fin d → ℝ)}
    {𝒰 : Set (Set (Fin d → ℝ))} (hfamily : IsPositiveHomotheticCopyFamilyOf C 𝒰)
    (h𝒰_pos : 0 < volume.real (⋃₀ 𝒰)) : C.Nonempty := by
  have hUnion_nonempty : (⋃₀ 𝒰).Nonempty := by
    -- a zero-volume union would contradict the strict positivity hypothesis.
    by_contra hEmpty
    have hzero : volume.real (⋃₀ 𝒰) = 0 := by
      simp [Set.not_nonempty_iff_eq_empty.mp hEmpty]
    linarith
  rcases hUnion_nonempty with ⟨x, hx⟩
  rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
  rcases hfamily U hU with ⟨center, r, hr, hU_eq⟩
  rw [hU_eq] at hxU
  rcases mem_singleton_add_smul_iff.mp hxU with ⟨c, hc, _⟩
  exact ⟨c, hc⟩

/-- Positive union volume forces one actual family member to have
positive Lebesgue volume. -/
private lemma memberWithPositiveVolume_of_positiveUnionVolume {d : ℕ} {C : Set (Fin d → ℝ)}
    {𝒰 : Set (Set (Fin d → ℝ))} (hC_open : IsOpen C) (hC_bounded : Bornology.IsBounded C)
    (hfamily : IsPositiveHomotheticCopyFamilyOf C 𝒰) (h𝒰_pos : 0 < volume.real (⋃₀ 𝒰)) :
    ∃ U ∈ 𝒰, 0 < volume.real U := by
  have hUnion_nonempty : (⋃₀ 𝒰).Nonempty := by
    -- the strict positivity hypothesis again rules out the empty union.
    by_contra hEmpty
    have hzero : volume.real (⋃₀ 𝒰) = 0 := by
      simp [Set.not_nonempty_iff_eq_empty.mp hEmpty]
    linarith
  have hC_nonempty : C.Nonempty := modelNonempty_of_positiveUnionVolume hfamily h𝒰_pos
  have hC_pos : 0 < volume.real C :=
    volumeReal_pos_of_open_of_bounded_of_nonempty hC_open hC_bounded hC_nonempty
  rcases hUnion_nonempty with ⟨x, hx⟩
  rcases mem_sUnion.1 hx with ⟨U, hU, hxU⟩
  rcases hfamily U hU with ⟨center, r, hr, hU_eq⟩
  have hvol_copy : 0 < volume.real (({center} : Set (Fin d → ℝ)) + r • C) := by
    -- positive dilates preserve strict positivity because the model itself has
    -- positive volume.
    rw [translatedSmul_volumeReal hC_open.measurableSet center hr]
    exact mul_pos (pow_pos hr _) hC_pos
  exact ⟨U, hU, by simpa [hU_eq] using hvol_copy⟩

/-- The Vitali lower bound for a centrally symmetric common model,
provided the family union has positive volume. -/
theorem disjoint_selection_of_originSymmetric_model
    (d : ℕ) (C : Set (Fin d → ℝ)) (𝒰 : Set (Set (Fin d → ℝ)))
    (hC_open : IsOpen C) (hC_bounded : Bornology.IsBounded C) (hC_convex : Convex ℝ C)
    (hC_symm : IsOriginSymmetric C) (hfamily : IsPositiveHomotheticCopyFamilyOf C 𝒰)
    (h𝒰_fin : volume (⋃₀ 𝒰) < ⊤) (h𝒰_pos : 0 < volume.real (⋃₀ 𝒰)) :
    HasLargeMeasureSelection 𝒰 := by
  intro ε hε
  by_cases hε_lt_one : ε < 1
  · by_cases hd : d = 0
    · subst hd
      obtain ⟨U, hU, hU_pos⟩ :=
        memberWithPositiveVolume_of_positiveUnionVolume hC_open hC_bounded hfamily h𝒰_pos
      have hU_nonempty : U.Nonempty := by
        -- a positive-volume set cannot be empty.
        by_contra hEmpty
        have hzero : volume.real U = 0 := by
          simp [Set.not_nonempty_iff_eq_empty.mp hEmpty]
        linarith
      have hUnion_nonempty : (⋃₀ 𝒰 : Set (Fin 0 → ℝ)).Nonempty := by
        -- the same positivity argument rules out the empty union.
        by_contra hEmpty
        have hzero : volume.real (⋃₀ 𝒰 : Set (Fin 0 → ℝ)) = 0 := by
          simp [Set.not_nonempty_iff_eq_empty.mp hEmpty]
        linarith
      have hU_univ : U = (Set.univ : Set (Fin 0 → ℝ)) := by
        -- every nonempty subset of the singleton `Fin 0 → ℝ` is the whole space.
        ext x
        constructor
        · intro hx
          simp
        · intro hx
          rcases hU_nonempty with ⟨y, hy⟩
          have hxy : x = y := Subsingleton.elim _ _
          simpa [hxy] using hy
      have hUnion_univ : (⋃₀ 𝒰 : Set (Fin 0 → ℝ)) = Set.univ := by
        -- the union is also a nonempty subset of the same singleton space.
        ext x
        constructor
        · intro hx
          simp
        · intro hx
          rcases hUnion_nonempty with ⟨y, hy⟩
          have hxy : x = y := Subsingleton.elim _ _
          simpa [hxy] using hy
      refine ⟨{U}, ?_, ?_, ?_⟩
      · -- the singleton selection is taken from the original family.
        intro V hV
        have hVU : V = U := by simpa using hV
        simpa [hVU] using hU
      · -- a singleton family is pairwise disjoint for the vacuous reason that it
        -- has no distinct members.
        intro V W hV hW hVW
        exfalso
        have hVU : V = U := by simpa using hV
        have hWU : W = U := by simpa using hW
        exact hVW (hVU.trans hWU.symm)
      · -- in dimension `0`, the union and the chosen member are both the whole
        -- singleton space, so strict positivity of `volume.real U` gives the estimate directly.
        have htarget : ((1 - ε) : ℝ) * volume.real U < volume.real U := by
          nlinarith [hε, hU_pos]
        simpa [hU_univ, hUnion_univ] using htarget
    · obtain ⟨τ, hτ_gt, hfactor⟩ := exists_almostThree_enlargementFactor hε hε_lt_one
      have hC_nonempty : C.Nonempty :=
        modelNonempty_of_positiveUnionVolume hfamily h𝒰_pos
      have hC_zero : (0 : Fin d → ℝ) ∈ C :=
        zero_mem_of_nonempty_of_convex_of_originSymmetric hC_convex hC_symm hC_nonempty
      obtain ⟨u, hu_disj, hu_count, hu_cover⟩ :=
        existsCountableDisjointCoveringSubfamily hd hC_open hC_nonempty hfamily h𝒰_fin hτ_gt
      let v : Set (Set (Fin d → ℝ)) := Subtype.val '' u
      have hv_count : v.Countable := hu_count.image Subtype.val
      have hv_disj : v.PairwiseDisjoint id := by
        -- the image family stays pairwise disjoint because the subtype selection
        -- was already pairwise disjoint before forgetting the membership proof.
        intro U hU V hV hUV
        rcases hU with ⟨U', hU', rfl⟩
        rcases hV with ⟨V', hV', rfl⟩
        exact hu_disj hU' hV' (by
          intro hEq
          apply hUV
          simpa using congrArg Subtype.val hEq)
      have hv_meas : ∀ V ∈ v, MeasurableSet V := by
        -- each selected member is still an open positive dilate of `C`.
        intro V hV
        rcases hV with ⟨W, hW, rfl⟩
        rcases hfamily W.1 W.2 with ⟨center, scale, hscale_pos, hW_eq⟩
        have hW_open : IsOpen W.1 := by
          rw [hW_eq, singleton_add]
          exact (Homeomorph.addLeft center).isOpenMap _ (hC_open.smul₀ hscale_pos.ne')
        exact hW_open.measurableSet
      have hv_fin : volume (⋃₀ v) < ⊤ := by
        -- the selected subfamily still lives inside the original family union.
        refine lt_of_le_of_lt (measure_mono ?_) h𝒰_fin
        intro x hx
        rcases mem_sUnion.1 hx with ⟨V, hV, hxV⟩
        rcases hV with ⟨W, hW, rfl⟩
        exact mem_sUnion.2 ⟨W.1, W.2, hxV⟩
      have hscaled :
          volume.real (⋃₀ 𝒰) ≤ ((1 + 2 * τ) : ℝ) ^ d * volume.real (⋃₀ v) :=
        measure_sUnion_le_scaledSelection hd hC_open hC_bounded hC_convex hC_symm hC_zero
          hfamily h𝒰_fin hu_count hu_disj hτ_gt hu_cover
      have hv_nonneg : 0 ≤ volume.real (⋃₀ v) := measureReal_nonneg
      have hcoef_nonneg : 0 ≤ ((1 - ε) / (3 : ℝ) ^ d : ℝ) := by
        exact div_nonneg (sub_nonneg.mpr hε_lt_one.le) (by positivity)
      have hscaled' :
          ((1 - ε) / (3 : ℝ) ^ d) * volume.real (⋃₀ 𝒰) ≤
            ((((1 - ε) / (3 : ℝ) ^ d) * ((1 + 2 * τ) : ℝ) ^ d) * volume.real (⋃₀ v)) := by
        -- multiply the whole-union estimate by the target coefficient.
        have hmul := mul_le_mul_of_nonneg_left hscaled hcoef_nonneg
        simpa [v, mul_assoc, mul_left_comm, mul_comm] using hmul
      have hfactor_lt_one : (((1 - ε) / (3 : ℝ) ^ d) * ((1 + 2 * τ) : ℝ) ^ d) < 1 := by
        -- the enlargement factor was chosen so that its scaled coefficient falls
        -- strictly below `1`.
        have hden_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
        have hpow_pos : 0 < (3 : ℝ) ^ d := by positivity
        have hmul_lt : ((1 + 2 * τ : ℝ) ^ d) * (1 - ε) < (3 : ℝ) ^ d := by
          exact (lt_div_iff₀ hden_pos).mp hfactor
        have hratio : (((1 - ε) * ((1 + 2 * τ : ℝ) ^ d)) / (3 : ℝ) ^ d) < 1 := by
          exact (div_lt_iff₀ hpow_pos).2 (by simpa [mul_comm] using hmul_lt)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hratio
      have htarget :
          ((1 - ε) / (3 : ℝ) ^ d) * volume.real (⋃₀ 𝒰) < volume.real (⋃₀ v) := by
        have hv_pos : 0 < volume.real (⋃₀ v) := by
          -- the selected union must still have positive volume because it controls
          -- the strictly positive full union after the fixed enlargement factor.
          by_contra hv_not_pos
          have hv_eq_zero : volume.real (⋃₀ v) = 0 := by
            exact le_antisymm (le_of_not_gt hv_not_pos) hv_nonneg
          have hunion_nonpos : volume.real (⋃₀ 𝒰) ≤ 0 := by
            simpa [hv_eq_zero] using hscaled
          exact (not_le_of_gt h𝒰_pos) hunion_nonpos
        have hstrict :
            ((((1 - ε) / (3 : ℝ) ^ d) * ((1 + 2 * τ) : ℝ) ^ d) * volume.real (⋃₀ v)) <
              1 * volume.real (⋃₀ v) := by
          exact mul_lt_mul_of_pos_right hfactor_lt_one hv_pos
        exact lt_of_le_of_lt hscaled' (by simpa using hstrict)
      obtain ⟨s, hs_subset, hs_disj, hs_sum⟩ :=
        existsFinset_sum_gt_of_lt_volumeReal_sUnion hv_count hv_disj hv_meas hv_fin htarget
      refine ⟨s, ?_, ?_, hs_sum⟩
      · -- every finite selected member comes from the image of the original family.
        intro V hV
        rcases hs_subset (by simpa using hV) with ⟨W, hW, rfl⟩
        exact W.2
      · -- pairwise disjointness is inherited from the finite truncation theorem.
        intro U V hU hV hUV
        exact hs_disj (by simpa using hU) (by simpa using hV) hUV
  · have hε_ge_one : 1 ≤ ε := le_of_not_gt hε_lt_one
    obtain ⟨U, hU, hU_pos⟩ :=
      memberWithPositiveVolume_of_positiveUnionVolume hC_open hC_bounded hfamily h𝒰_pos
    refine ⟨{U}, ?_, ?_, ?_⟩
    · -- the singleton selection is again drawn from the original family.
      intro V hV
      have hVU : V = U := by simpa using hV
      simpa [hVU] using hU
    · -- singleton selections are pairwise disjoint vacuously.
      intro V W hV hW hVW
      exfalso
      have hVU : V = U := by simpa using hV
      have hWU : W = U := by simpa using hW
      exact hVW (hVU.trans hWU.symm)
    · -- once `ε ≥ 1`, the requested lower bound is nonpositive, so any positive
      -- volume member suffices.
      have hcoef_nonpos : ((1 - ε) / (3 : ℝ) ^ d : ℝ) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        linarith [hε_ge_one]
      have hleft_nonpos :
          ((1 - ε) / (3 : ℝ) ^ d) * volume.real (⋃₀ 𝒰) ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos measureReal_nonneg
      have hsum_pos : 0 < ({U} : Finset (Set (Fin d → ℝ))).sum (fun V ↦ volume.real V) := by
        simpa using hU_pos
      exact lt_of_le_of_lt hleft_nonpos hsum_pos

/-- Two members that share a common homothetic model are homothetic to
each other. -/
theorem copy_of_common_model {C U V : Set (Fin 2 → ℝ)}
    (hU : IsPositiveHomotheticCopyOf C U) (hV : IsPositiveHomotheticCopyOf C V) :
    IsPositiveHomotheticCopyOf U V := by
  rcases hU with ⟨x, r, hr, rfl⟩
  rcases hV with ⟨y, s, hs, rfl⟩
  refine ⟨y - (s / r) • x, s / r, div_pos hs hr, ?_⟩
  ext p
  constructor
  · intro hp
    rcases mem_singleton_add_smul_iff.mp hp with ⟨c, hc, hp_eq⟩
    refine mem_singleton_add_smul_iff.mpr ⟨x + r • c, ?_, ?_⟩
    · exact mem_singleton_add_smul_iff.mpr ⟨c, hc, rfl⟩
    · -- choose the corresponding point of `U`, then the two affine descriptions
      -- differ only by a one-line scalar-distribution identity.
      calc
        p = y + s • c := hp_eq
        _ = (y - (s / r) • x) + (s / r) • (x + r • c) := by
              ext i
              simp [Pi.smul_apply]
              field_simp [hr.ne']
              ring
  · intro hp
    rcases mem_singleton_add_smul_iff.mp hp with ⟨u, hu, hp_eq⟩
    rcases mem_singleton_add_smul_iff.mp hu with ⟨c, hc, hu_eq⟩
    refine mem_singleton_add_smul_iff.mpr ⟨c, hc, ?_⟩
    calc
      p = (y - (s / r) • x) + (s / r) • u := hp_eq
      _ = (y - (s / r) • x) + (s / r) • (x + r • c) := by rw [hu_eq]
      _ = y + s • c := by
            ext i
            simp [Pi.smul_apply]
            field_simp [hr.ne']
            ring

end MeasureTheory.Homothetic
