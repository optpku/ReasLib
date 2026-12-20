/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Obverse
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Gauge
import ReasLib.Analysis.Convex.Gauge.Function
import ReasLib.Data.EReal.RealBounds
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Obverses of indicators and gauges

The obverse of the extended indicator of a set in finite real coordinates is its
Minkowski gauge. The gauge is the infimum of positive dilation factors whose
dilates contain the point, with value `⊤` when no such factor exists.

For a closed convex set containing the origin, the gauge has the original set as
its unit sublevel set, and taking its obverse recovers the extended indicator.
When the set is absorbing and contains the origin, the extended gauge agrees
with the real gauge.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Pointwise Topology

/-- At a positive scale, the perspective of a set indicator is at most one exactly
on the scaled set. -/
lemma extendedIndicator_perspective_le_one_iff {n : ℕ} {C : Set (Fin n → ℝ)} {t : ℝ}
    (ht : 0 < t) (x : Fin n → ℝ) :
    (t : EReal) * extendedIndicator C (t⁻¹ • x) ≤ (1 : EReal) ↔ x ∈ t • C := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt ht)]
  by_cases hx : t⁻¹ • x ∈ C
  · simp [hx]
  · have hone : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top (1 : ℝ)
    simp [hx, EReal.coe_mul_top_of_pos ht, hone]

/-- The obverse of a set's extended indicator is its Minkowski gauge, with value
`⊤` at points outside all positive dilates. -/
theorem obverseConvex_extendedIndicator_eq_minkowskiGauge {n : ℕ} (C : Set (Fin n → ℝ)) :
    obverseConvex (extendedIndicator C) = minkowskiGauge C := by
  funext x
  rw [minkowskiGauge_eq_sInf]
  unfold obverseConvex
  apply congrArg (sInf : Set EReal → EReal)
  ext μ
  constructor
  · rintro ⟨t, ht, rfl, hle⟩
    exact ⟨t, ⟨ht, (extendedIndicator_perspective_le_one_iff ht x).1 hle⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hx⟩, rfl⟩
    exact ⟨t, ht, rfl, (extendedIndicator_perspective_le_one_iff ht x).2 hx⟩

/-- The obverse of a set indicator is the coerced real gauge when the set contains
zero and its nonnegative dilates cover the space. -/
lemma obverseConvex_extendedIndicator_eq_coe_gauge {n : ℕ} (C : Set (Fin n → ℝ))
    (h0C : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    obverseConvex (extendedIndicator C) = fun x => (gauge C x : EReal) := by
  rw [obverseConvex_extendedIndicator_eq_minkowskiGauge]
  funext x
  by_cases hx : x = 0
  · subst x
    rw [gauge_zero, EReal.coe_zero, minkowskiGauge_eq_sInf]
    refine Eq.trans ?_ sInf_pos_real_eq_zero
    apply congrArg (sInf : Set EReal → EReal)
    ext μ
    constructor
    · rintro ⟨t, ⟨ht, _⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht, ⟨0, h0C, smul_zero t⟩⟩, rfl⟩
  · let A : Set ℝ := {r | 0 ≤ r ∧ ∃ y ∈ C, x = r • y}
    have hA : A = {r | 0 < r ∧ x ∈ r • C} := by
      ext r
      constructor
      · rintro ⟨hr, y, hy, hxy⟩
        have hrne : r ≠ 0 := by
          rintro rfl
          exact hx (by simpa using hxy)
        exact ⟨lt_of_le_of_ne hr (Ne.symm hrne), y, hy, hxy.symm⟩
      · rintro ⟨hr, y, hy, hxy⟩
        exact ⟨hr.le, y, hy, hxy.symm⟩
    obtain ⟨r, hr, y, hy, hxy⟩ := hCabs x
    rw [gauge_eq_sInf_nonneg, minkowskiGauge_eq_sInf, ← hA]
    exact sInf_coe_image_eq_sInf_real ⟨r, hr, y, hy, hxy.symm⟩ ⟨0, fun _ h => h.1⟩

/-- The perspective of the Minkowski gauge is constant along the positive scales
at a fixed point, since rescaling the admissible scales preserves the gauge infimum. -/
private lemma minkowskiGauge_perspective {n : ℕ} (C : Set (Fin n → ℝ))
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (t : EReal) * minkowskiGauge C (t⁻¹ • x) = minkowskiGauge C x := by
  let A : Set EReal := Real.toEReal '' {r : ℝ | 0 < r ∧ t⁻¹ • x ∈ r • C}
  let B : Set EReal := Real.toEReal '' {r : ℝ | 0 < r ∧ x ∈ r • C}
  let e := EReal.mulPosOrderIso t ht
  rw [minkowskiGauge_eq_sInf C (t⁻¹ • x), minkowskiGauge_eq_sInf C x]
  change e (sInf A) = sInf B
  rw [e.map_sInf A, ← sInf_image (s := A) (f := e)]
  apply congrArg (sInf : Set EReal → EReal)
  apply Set.ext
  intro μ
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, hx⟩, rfl⟩, rfl⟩
    refine ⟨t * r, ⟨mul_pos ht hr, ?_⟩, ?_⟩
    · rw [← smul_smul, Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt ht)]
      exact hx
    · change ((t * r : ℝ) : EReal) = (t : EReal) * (r : EReal)
      exact EReal.coe_mul _ _
  · rintro ⟨r, ⟨hr, hx⟩, rfl⟩
    have htr : t * (r / t) = r := by field_simp [ne_of_gt ht]
    refine ⟨((r / t : ℝ) : EReal), ⟨r / t, ⟨div_pos hr ht, ?_⟩, rfl⟩, ?_⟩
    · rw [← Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt ht), smul_smul, htr]
      exact hx
    · change (t : EReal) * ((r / t : ℝ) : EReal) = (r : EReal)
      rw [← EReal.coe_mul, htr]

/-- A closed convex set containing zero is the unit sublevel set of its
extended-real Minkowski gauge. -/
private lemma minkowskiGauge_le_one_iff_mem {n : ℕ} {C : Set (Fin n → ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : (0 : Fin n → ℝ) ∈ C)
    (x : Fin n → ℝ) : minkowskiGauge C x ≤ (1 : EReal) ↔ x ∈ C := by
  rw [minkowskiGauge_eq_sInf]
  constructor
  · intro hx
    have hmem (ε : ℝ) (hε : 0 < ε) : (1 + ε)⁻¹ • x ∈ C := by
      have hlt : sInf (Real.toEReal '' {r : ℝ | 0 < r ∧ x ∈ r • C}) <
          ((1 + ε : ℝ) : EReal) := hx.trans_lt (by exact_mod_cast (lt_add_of_pos_right 1 hε))
      obtain ⟨_, ⟨r, ⟨hr, y, hy, rfl⟩, rfl⟩, hrlt⟩ := sInf_lt_iff.mp hlt
      have hrlt' : r < 1 + ε := EReal.coe_lt_coe_iff.mp hrlt
      have hdenom : 0 < 1 + ε := by linarith
      rw [smul_smul, ← div_eq_inv_mul]
      exact hconv.smul_mem_of_zero_mem h0 hy
        ⟨(div_pos hr hdenom).le, (div_le_one hdenom).2 hrlt'.le⟩
    let r : ℕ → ℝ := fun k => 1 + (k : ℝ)⁻¹
    have ht : Filter.Tendsto r Filter.atTop (𝓝 1) := by
      simpa [r] using
        (tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have hs : Continuous (fun a : ℝ => a • x) := continuous_id.smul continuous_const
    have ht' : Filter.Tendsto (fun k => (r k)⁻¹ • x) Filter.atTop (𝓝 x) := by
      simpa only [Function.comp_def, inv_one, one_smul] using
        (hs.tendsto (1 : ℝ)⁻¹).comp (ht.inv₀ one_ne_zero)
    apply hclosed.mem_of_tendsto ht'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_le_iff.mp hk)
    exact hmem _ (inv_pos.mpr hk')
  · intro hx
    refine sInf_le ?_
    exact ⟨1, ⟨one_pos, by simpa using hx⟩, EReal.coe_one⟩

/-- A function whose perspective is invariant under positive scaling has the
extended indicator of its unit sublevel as its obverse. -/
private lemma obverseConvex_eq_extendedIndicator_of_perspective {n : ℕ}
    (k : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hperspective : ∀ x {t : ℝ}, 0 < t → (t : EReal) * k (t⁻¹ • x) = k x)
    (hsub : ∀ x, k x ≤ (1 : EReal) ↔ x ∈ C) :
    obverseConvex k = extendedIndicator C := by
  funext x
  by_cases hx : x ∈ C
  · rw [extendedIndicator_of_mem hx]
    unfold obverseConvex
    refine Eq.trans ?_ sInf_pos_real_eq_zero
    apply congrArg (sInf : Set EReal → EReal)
    ext μ
    constructor
    · rintro ⟨t, ht, rfl, _⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl, (hperspective x ht).symm ▸ (hsub x).2 hx⟩
  · rw [extendedIndicator_of_not_mem hx]
    unfold obverseConvex
    apply sInf_eq_top.mpr
    rintro μ ⟨t, ht, rfl, hle⟩
    rw [hperspective x ht] at hle
    exact (hx ((hsub x).1 hle)).elim

/-- The obverse of the extended Minkowski gauge of a closed convex set containing
zero is the set's extended indicator. -/
theorem obverseConvex_minkowskiGauge_eq_extendedIndicator {n : ℕ} (C : Set (Fin n → ℝ))
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : (0 : Fin n → ℝ) ∈ C) :
    obverseConvex (minkowskiGauge C) = extendedIndicator C :=
  obverseConvex_eq_extendedIndicator_of_perspective _ C (minkowskiGauge_perspective C)
    (minkowskiGauge_le_one_iff_mem hclosed hconv h0)

/-- The obverse of the coerced real gauge of a closed convex set containing zero
is the set's extended indicator when its nonnegative dilates cover the space. -/
lemma obverseConvex_coe_gauge_eq_extendedIndicator {n : ℕ} (C : Set (Fin n → ℝ))
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0C : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    obverseConvex (fun x => (gauge C x : EReal)) = extendedIndicator C := by
  let k : (Fin n → ℝ) → EReal := fun x => (gauge C x : EReal)
  have hk : IsGauge k := isGauge_coe_gauge hC_closed hC_conv h0C hCabs
  have hC : C = {x | k x ≤ (1 : EReal)} :=
    eq_sublevel_one_of_gauge_eq hC_closed hC_conv h0C hCabs rfl
  apply obverseConvex_eq_extendedIndicator_of_perspective k C
  · intro x t ht
    simpa [smul_smul, ne_of_gt ht] using (hk.2.2.1 (t⁻¹ • x) t ht.le).symm
  · intro x
    exact (Set.ext_iff.mp hC x).symm
