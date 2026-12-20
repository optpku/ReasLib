/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Data.EReal.Function
import ReasLib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Composition of convex functions

A convex nondecreasing outer function composed with a convex inner function
is convex when the inner image lies in the outer convexity domain. In the
real-valued case, monotonicity on the image itself suffices. For functions
with extended-real values above negative infinity, the module also proves
convexity of the composed real-height epigraph when the outer function is
finite and nondecreasing on the convex hull of the inner function's finite
range and is extended to send positive infinity to positive infinity.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2nd ed., 2018), Chapter 3.
-/

namespace ConvexOn

section

universe u v w x

variable {𝕜 : Type u} [Semiring 𝕜] [PartialOrder 𝕜]
variable {X : Type v} [AddCommMonoid X] [SMul 𝕜 X]
variable {Y : Type w} [AddCommMonoid Y] [PartialOrder Y] [SMul 𝕜 Y]
variable {Z : Type x} [AddCommMonoid Z] [PartialOrder Z] [SMul 𝕜 Z]
variable {domψ : Set X} {I : Set Y} {ψ : X → Y} {φ : Y → Z}

/-- If `ψ` is convex on `domψ` and maps it into a set `I` on which `φ`
is convex and nondecreasing, then `φ ∘ ψ` is convex on `domψ`. -/
public theorem comp_of_monotoneOn
    (hφ : ConvexOn 𝕜 I φ) (hψ : ConvexOn 𝕜 domψ ψ)
    (hφ_mono : MonotoneOn φ I) (hψ_maps : Set.MapsTo ψ domψ I) :
    ConvexOn 𝕜 domψ (φ ∘ ψ) := by
  refine ⟨hψ.1, ?_⟩
  intro x hx y hy a b ha hb hab
  -- First place the convex combination back in the domain of `ψ`.
  have hcombo_dom : a • x + b • y ∈ domψ := hψ.1 hx hy ha hb hab
  -- Next record that every value of `ψ` we use lies in the convex domain of `φ`.
  have hxI : ψ x ∈ I := hψ_maps hx
  have hyI : ψ y ∈ I := hψ_maps hy
  have hcomboψI : ψ (a • x + b • y) ∈ I := hψ_maps hcombo_dom
  -- Apply convexity of `ψ` to obtain the inner Jensen inequality.
  have hψ_le : ψ (a • x + b • y) ≤ a • ψ x + b • ψ y := hψ.2 hx hy ha hb hab
  -- The convexity set of `φ` also contains the convex combination of `ψ x` and `ψ y`.
  have hcomboI : a • ψ x + b • ψ y ∈ I := hφ.1 hxI hyI ha hb hab
  -- Monotonicity of `φ` transfers the inner inequality to the outer function.
  exact (hφ_mono hcomboψI hcomboI hψ_le).trans <|
    -- Convexity of `φ` yields the final Jensen inequality for the composition.
    hφ.2 hxI hyI ha hb hab

/-- If `ψ` is convex on `domψ` and `φ` is convex and nondecreasing on all of `Y`,
then `φ ∘ ψ` is convex on `domψ`. Monotonicity of `φ` transfers the convexity
bound for `ψ` before the convexity inequality for `φ` is applied. -/
public theorem comp_of_monotone (hφ : ConvexOn 𝕜 Set.univ φ) (hψ : ConvexOn 𝕜 domψ ψ)
    (hφ_mono : Monotone φ) :
    ConvexOn 𝕜 domψ (φ ∘ ψ) := by
  have hψ_maps : Set.MapsTo ψ domψ Set.univ := by
    intro x hx
    simp
  simpa using comp_of_monotoneOn hφ hψ (hφ_mono.monotoneOn Set.univ) hψ_maps

end

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]
variable {domψ : Set X} {I : Set ℝ} {ψ : X → ℝ} {φ : ℝ → ℝ}

/-- Restricting `ψ` to the scalar segment between two domain points keeps
the resulting one-variable map convex on `[0,1]`. -/
private lemma segment_restriction_convexOn_Icc
    (hψ : ConvexOn ℝ domψ ψ) {x y : X} (hx : x ∈ domψ) (hy : y ∈ domψ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ψ ((1 - t) • x + t • y)) := by
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro a ha b hb μ ν hμ hν hμν
  have ha_dom : (1 - a) • x + a • y ∈ domψ := by
    -- The first sampled point lies on the segment joining `x` and `y`.
    exact hψ.1 hx hy (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel _ _)
  have hb_dom : (1 - b) • x + b • y ∈ domψ := by
    -- The second sampled point lies on the same segment.
    exact hψ.1 hx hy (sub_nonneg.mpr hb.2) hb.1 (sub_add_cancel _ _)
  have hcombo :
      (1 - (μ * a + ν * b)) • x + (μ * a + ν * b) • y =
        μ • ((1 - a) • x + a • y) + ν • ((1 - b) • x + b • y) := by
    -- This rewrites the segment point at `μa + νb` as the convex combination of the segment points
    -- at `a` and `b`.
    have hxcoeff : 1 - (μ * a + ν * b) = μ * (1 - a) + ν * (1 - b) := by
      nlinarith [hμν]
    rw [hxcoeff, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul]
    abel_nf
  -- After the algebraic rewrite, convexity of `ψ` applies directly.
  simpa [smul_eq_mul, hcombo] using hψ.2 ha_dom hb_dom hμ hν hμν

/-- Any value of the scalar segment restriction comes from a point of
`domψ`, so it belongs to `ψ '' domψ`. -/
private lemma segment_value_mem_image
    (hψ : ConvexOn ℝ domψ ψ) {x y : X} (hx : x ∈ domψ) (hy : y ∈ domψ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ψ ((1 - t) • x + t • y) ∈ ψ '' domψ := by
  -- The segment point itself lies in `domψ`, so its image lies in `ψ '' domψ`.
  refine ⟨(1 - t) • x + t • y, ?_, rfl⟩
  exact hψ.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

/-- The segment restriction is continuous on the open interval `(0,1)`. -/
private lemma segment_restriction_continuousOn_Ioo
    (hψ : ConvexOn ℝ domψ ψ) {x y : X} (hx : x ∈ domψ) (hy : y ∈ domψ) :
    ContinuousOn (fun t : ℝ ↦ ψ ((1 - t) • x + t • y)) (Set.Ioo (0 : ℝ) 1) := by
  -- Restrict the convex segment map from `[0,1]` to its open interior, where convex functions are
  -- automatically continuous.
  exact ((segment_restriction_convexOn_Icc hψ hx hy).subset Set.Ioo_subset_Icc_self
    (convex_Ioo (0 : ℝ) 1)).continuousOn isOpen_Ioo

/-- The image of a continuous real-valued map on `(0,1)` is an interval. -/
private lemma image_Ioo_ordConnected {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo (0 : ℝ) 1)) :
    Set.OrdConnected (g '' Set.Ioo (0 : ℝ) 1) := by
  -- Continuous images of preconnected sets remain preconnected, hence interval-shaped in `ℝ`.
  exact (isPreconnected_Ioo.image g hg).ordConnected

/-- If a convex real function is nondecreasing between two domain points,
it stays monotone to the right. -/
private lemma convexOn_monotoneOn_Ici_of_le {J : Set ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ J g) {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (huv : u < v)
    (hguv : g u ≤ g v) :
    MonotoneOn g (J ∩ Set.Ici v) := by
  intro s hs t ht hst
  have hvs : v ≤ s := hs.2
  rcases eq_or_lt_of_le hvs with rfl | hvs_strict
  · -- The base comparison already shows the function does not decrease past `v`.
    simpa using hg.le_right_of_left_le'' hu ht.1 huv ht.2 hguv
  have hgv : g v ≤ g s := by
    -- First push the base comparison from `v` to the intermediate point `s`.
    exact hg.le_right_of_left_le'' hu hs.1 huv hs.2 hguv
  -- Then reuse the same propagation step from `s` to `t`.
  exact hg.le_right_of_left_le'' hv ht.1 hvs_strict hst hgv

/-- The image of a real function on the open unit interval is either subsingleton
or contains a strict ordered pair. -/
private lemma interior_image_subsingleton_or_exists_lt {g : ℝ → ℝ} :
    Set.Subsingleton (g '' Set.Ioo (0 : ℝ) 1) ∨
      ∃ u v, u ∈ g '' Set.Ioo (0 : ℝ) 1 ∧ v ∈ g '' Set.Ioo (0 : ℝ) 1 ∧ u < v := by
  classical
  by_cases hlt : ∃ u v, u ∈ g '' Set.Ioo (0 : ℝ) 1 ∧ v ∈ g '' Set.Ioo (0 : ℝ) 1 ∧ u < v
  · exact Or.inr hlt
  · left
    intro u hu v hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact False.elim (hlt ⟨u, v, hu, hv, huv⟩)
    · rfl
    · exact False.elim (hlt ⟨v, u, hv, hu, hvu⟩)

/-- If a convex function on the closed unit interval has constant interior values, then composing
it with a function monotone on its image preserves convexity. The constant interior value lies
below both endpoint values. -/
private lemma convex_on_Icc_comp_of_monotoneOn_image_of_subsingleton_Ioo_image {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (_hφ : ConvexOn ℝ I φ)
    (hφ_mono : MonotoneOn φ (g '' Set.Icc (0 : ℝ) 1))
    (_himage : g '' Set.Icc (0 : ℝ) 1 ⊆ I)
    (hsub : Set.Subsingleton (g '' Set.Ioo (0 : ℝ) 1)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (φ ∘ g) := by
  let c : ℝ := g (1 / 2)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hquarter_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hthree_quarter_mem : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hconst :
      ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → g s = c := by
    intro s hs
    apply hsub
    · exact ⟨s, hs, rfl⟩
    · exact ⟨1 / 2, hhalf_mem, rfl⟩
  have hc_le_left : c ≤ g 0 := by
    have hquarter_eq : g (1 / 4 : ℝ) = c := hconst hquarter_mem
    have hhalf_eq : g (1 / 2 : ℝ) = c := hconst hhalf_mem
    have hconv :=
      hg.2 (x := (0 : ℝ)) (y := (1 / 2 : ℝ)) (by constructor <;> norm_num)
        (by constructor <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    -- The midpoint comparison bounds the constant interior value by the left endpoint.
    have hpoint : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ) = 1 / 4 := by
      norm_num [smul_eq_mul]
    rw [hpoint, hquarter_eq, hhalf_eq] at hconv
    simp only [smul_eq_mul] at hconv
    linarith
  have hc_le_right : c ≤ g 1 := by
    have hhalf_eq : g (1 / 2 : ℝ) = c := hconst hhalf_mem
    have hthree_quarter_eq : g (3 / 4 : ℝ) = c := hconst hthree_quarter_mem
    have hconv :=
      hg.2 (x := (1 / 2 : ℝ)) (y := (1 : ℝ)) (by constructor <;> norm_num)
        (by constructor <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    -- The midpoint comparison bounds the constant interior value by the right endpoint.
    have hpoint : (1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 3 / 4 := by
      norm_num [smul_eq_mul]
    rw [hpoint, hthree_quarter_eq, hhalf_eq] at hconv
    simp only [smul_eq_mul] at hconv
    linarith
  have hφc_le :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → φ c ≤ φ (g t) := by
    intro t ht
    by_cases htIoo : t ∈ Set.Ioo (0 : ℝ) 1
    · -- Every interior point has the same image value `c`.
      simp [hconst htIoo]
    · have ht_eq : t = 0 ∨ t = 1 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact Or.inl rfl
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact Or.inr rfl
        exact False.elim (htIoo ⟨ht0, ht1⟩)
      rcases ht_eq with rfl | rfl
      · have hc_mem : c ∈ g '' Set.Icc (0 : ℝ) 1 := by
          exact ⟨1 / 2, Set.Ioo_subset_Icc_self hhalf_mem, rfl⟩
        have hzero_mem : g 0 ∈ g '' Set.Icc (0 : ℝ) 1 := by
          exact ⟨0, by constructor <;> norm_num, rfl⟩
        exact hφ_mono hc_mem hzero_mem hc_le_left
      · have hc_mem : c ∈ g '' Set.Icc (0 : ℝ) 1 := by
          exact ⟨1 / 2, Set.Ioo_subset_Icc_self hhalf_mem, rfl⟩
        have hone_mem : g 1 ∈ g '' Set.Icc (0 : ℝ) 1 := by
          exact ⟨1, by constructor <;> norm_num, rfl⟩
        exact hφ_mono hc_mem hone_mem hc_le_right
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  let m : ℝ := a * x + b * y
  change φ (g m) ≤ a * φ (g x) + b * φ (g y)
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
    exact (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  by_cases hmIoo : m ∈ Set.Ioo (0 : ℝ) 1
  · have hm_eq : g m = c := hconst hmIoo
    -- Once the midpoint lands in the interior, both endpoint and interior values dominate `φ c`.
    calc
      φ (g m) = φ c := by rw [hm_eq]
      _ = a * φ c + b * φ c := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * φ (g x) + b * φ (g y) := by
        gcongr
        · exact hφc_le hx
        · exact hφc_le hy
  · have hm_eq : m = 0 ∨ m = 1 := by
      rcases eq_or_lt_of_le hm_mem.1 with hm0 | hm0
      · exact Or.inl hm0.symm
      rcases eq_or_lt_of_le hm_mem.2 with hm1 | hm1
      · exact Or.inr hm1
      exact False.elim (hmIoo ⟨hm0, hm1⟩)
    rcases hm_eq with hm0 | hm1
    · -- A zero weighted sum forces each positive-weight input to be zero.
      have hsum : a * x + b * y = 0 := hm0
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_one : b = 1 := by simpa using hab
        have hy0 : y = 0 := by simpa [hb_one] using hsum
        simp [hm0, hb_one, hy0]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha_one : a = 1 := by simpa using hab
          have hx0 : x = 0 := by simpa [ha_one] using hsum
          simp [hm0, ha_one, hx0]
        · have hax := mul_nonneg ha hx.1
          have hby := mul_nonneg hb hy.1
          have hx0 : x = 0 := (mul_eq_zero.mp (show a * x = 0 by linarith)).resolve_left
            ha_pos.ne'
          have hy0 : y = 0 := (mul_eq_zero.mp (show b * y = 0 by linarith)).resolve_left
            hb_pos.ne'
          simp [hm0, hx0, hy0, ← add_mul, hab]
    · -- At one, the weighted distances to the endpoint sum to zero.
      have hsum : a * x + b * y = 1 := hm1
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_one : b = 1 := by simpa using hab
        have hy1 : y = 1 := by simpa [hb_one] using hsum
        simp [hm1, hb_one, hy1]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha_one : a = 1 := by simpa using hab
          have hx1 : x = 1 := by simpa [ha_one] using hsum
          simp [hm1, ha_one, hx1]
        · have hdist : a * (1 - x) + b * (1 - y) = 0 := by
            rw [mul_sub, mul_sub, mul_one, mul_one]
            linarith
          have hax := mul_nonneg ha (sub_nonneg.mpr hx.2)
          have hby := mul_nonneg hb (sub_nonneg.mpr hy.2)
          have hx1 : x = 1 := (sub_eq_zero.mp
            ((mul_eq_zero.mp (show a * (1 - x) = 0 by linarith)).resolve_left ha_pos.ne')).symm
          have hy1 : y = 1 := (sub_eq_zero.mp
            ((mul_eq_zero.mp (show b * (1 - y) = 0 by linarith)).resolve_left hb_pos.ne')).symm
          simp [hm1, hx1, hy1, ← add_mul, hab]

/-- If an ordered comparison value lies above one interior-image point but
is not itself in the interior image, then it must lie to the right of any fixed interior witness. -/
private lemma right_witness_le_of_not_mem_interior_image {S : Set ℝ} (hS : Set.OrdConnected S)
    {s v w : ℝ} (hs : s ∈ S) (hv : v ∈ S) (hsw : s ≤ w) (hw : w ∉ S) :
    v ≤ w := by
  -- If `w < v`, then interval-connectedness forces `w` back into `S`, contradiction.
  by_contra hvw
  have hwv : w < v := lt_of_not_ge hvw
  have hw_mem : w ∈ Set.Icc s v := ⟨hsw, hwv.le⟩
  exact hw ((hS.out hs hv) hw_mem)

/-- Once the comparison value `w` sits to the right of the fixed witness
`v`, monotonicity on the image and on the right tail of `I` bounds `φ s` by `φ w`. -/
private lemma phi_le_comparison_value_of_not_mem_interior_image {g : ℝ → ℝ}
    (hS : Set.OrdConnected (g '' Set.Ioo (0 : ℝ) 1))
    (himage : g '' Set.Icc (0 : ℝ) 1 ⊆ I) {s v w : ℝ}
    (hs : s ∈ g '' Set.Ioo (0 : ℝ) 1) (hv : v ∈ g '' Set.Ioo (0 : ℝ) 1) (hsw : s ≤ w)
    (hwI : w ∈ I) (hw : w ∉ g '' Set.Ioo (0 : ℝ) 1)
    (hφ_mono : MonotoneOn φ (g '' Set.Icc (0 : ℝ) 1))
    (hφ_right : MonotoneOn φ (I ∩ Set.Ici v)) :
    φ s ≤ φ w := by
  have hsIcc : s ∈ g '' Set.Icc (0 : ℝ) 1 := by
    rcases hs with ⟨t, ht, rfl⟩
    exact ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
  have hvIcc : v ∈ g '' Set.Icc (0 : ℝ) 1 := by
    rcases hv with ⟨t, ht, rfl⟩
    exact ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
  have hsI : s ∈ I := himage hsIcc
  have hvI : v ∈ I := himage hvIcc
  have hvw : v ≤ w := right_witness_le_of_not_mem_interior_image hS hs hv hsw hw
  by_cases hvs : v ≤ s
  · -- When `s` is already to the right of `v`, the tail monotonicity compares `s` directly to `w`.
    exact hφ_right ⟨hsI, hvs⟩ ⟨hwI, hvw⟩ hsw
  · -- Otherwise first move from `s` up to `v` along the image, then from `v` to `w` on the tail.
    have hsv : s ≤ v := le_of_not_ge hvs
    have hφsv : φ s ≤ φ v := hφ_mono hsIcc hvIcc hsv
    have hv_mem_Ici : v ∈ Set.Ici v := by
      show v ≤ v
      exact le_rfl
    have hφvw : φ v ≤ φ w := hφ_right ⟨hvI, hv_mem_Ici⟩ ⟨hwI, hvw⟩ hvw
    exact le_trans hφsv hφvw

/-- If the interior image contains a strictly ordered pair, convexity of the outer function on a
containing set and monotonicity on the image suffice for convexity of the composition on the closed
unit interval. The ordered pair gives monotonicity on the right tail of the containing set. -/
private lemma convex_on_Icc_comp_of_monotoneOn_image_of_strict_pair {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (_hφ : ConvexOn ℝ I φ)
    (hφ_mono : MonotoneOn φ (g '' Set.Icc (0 : ℝ) 1))
    (_himage : g '' Set.Icc (0 : ℝ) 1 ⊆ I)
    {u v : ℝ} (hu : u ∈ g '' Set.Ioo (0 : ℝ) 1) (hv : v ∈ g '' Set.Ioo (0 : ℝ) 1)
    (huv : u < v) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (φ ∘ g) := by
  have hcont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) := by
    -- The interior restriction of a convex real function is continuous.
    exact ((hg.subset Set.Ioo_subset_Icc_self (convex_Ioo (0 : ℝ) 1)).continuousOn isOpen_Ioo)
  have hS : Set.OrdConnected (g '' Set.Ioo (0 : ℝ) 1) := image_Ioo_ordConnected hcont
  have huIcc : u ∈ g '' Set.Icc (0 : ℝ) 1 := by
    rcases hu with ⟨t, ht, rfl⟩
    exact ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
  have hvIcc : v ∈ g '' Set.Icc (0 : ℝ) 1 := by
    rcases hv with ⟨t, ht, rfl⟩
    exact ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
  have huI : u ∈ I := _himage huIcc
  have hvI : v ∈ I := _himage hvIcc
  have hφuv : φ u ≤ φ v := hφ_mono huIcc hvIcc huv.le
  have hφ_right : MonotoneOn φ (I ∩ Set.Ici v) :=
    convexOn_monotoneOn_Ici_of_le _hφ huI hvI huv hφuv
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  let m : ℝ := a * x + b * y
  change φ (g m) ≤ a * φ (g x) + b * φ (g y)
  let w : ℝ := a * g x + b * g y
  have hx_image : g x ∈ g '' Set.Icc (0 : ℝ) 1 := ⟨x, hx, rfl⟩
  have hy_image : g y ∈ g '' Set.Icc (0 : ℝ) 1 := ⟨y, hy, rfl⟩
  have hxI : g x ∈ I := _himage hx_image
  have hyI : g y ∈ I := _himage hy_image
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
    exact (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  by_cases hmIoo : m ∈ Set.Ioo (0 : ℝ) 1
  · have hs : g m ∈ g '' Set.Ioo (0 : ℝ) 1 := ⟨m, hmIoo, rfl⟩
    have hsIcc : g m ∈ g '' Set.Icc (0 : ℝ) 1 := ⟨m, Set.Ioo_subset_Icc_self hmIoo, rfl⟩
    have hgmw : g m ≤ w := by
      -- Convexity of `g` gives the inner Jensen comparison value.
      simpa [m, w, smul_eq_mul] using hg.2 hx hy ha hb hab
    have hwI : w ∈ I := by
      -- The outer convexity domain contains the scalar Jensen combination of `g x` and `g y`.
      simpa [w, smul_eq_mul] using _hφ.1 hxI hyI ha hb hab
    have hφgmw : φ (g m) ≤ φ w := by
      by_cases hwS : w ∈ g '' Set.Ioo (0 : ℝ) 1
      · -- If the comparison value stays in the interior image, monotonicity on the image suffices.
        have hwIcc : w ∈ g '' Set.Icc (0 : ℝ) 1 := by
          rcases hwS with ⟨t, ht, htw⟩
          exact ⟨t, Set.Ioo_subset_Icc_self ht, htw⟩
        exact hφ_mono hsIcc hwIcc hgmw
      · -- Otherwise the comparison value sits to the right of the fixed interior witness `v`.
        exact phi_le_comparison_value_of_not_mem_interior_image hS _himage hs hv hgmw hwI hwS
          hφ_mono hφ_right
    have hφw : φ w ≤ a * φ (g x) + b * φ (g y) := by
      -- Convexity of `φ` on `I` closes the outer Jensen step.
      simpa [w, smul_eq_mul] using _hφ.2 hxI hyI ha hb hab
    exact le_trans hφgmw hφw
  · have hm_eq : m = 0 ∨ m = 1 := by
      rcases eq_or_lt_of_le hm_mem.1 with hm0 | hm0
      · exact Or.inl hm0.symm
      rcases eq_or_lt_of_le hm_mem.2 with hm1 | hm1
      · exact Or.inr hm1
      exact False.elim (hmIoo ⟨hm0, hm1⟩)
    rcases hm_eq with hm0 | hm1
    · -- A zero weighted sum forces each positive-weight input to be zero.
      have hsum : a * x + b * y = 0 := hm0
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_one : b = 1 := by simpa using hab
        have hy0 : y = 0 := by simpa [hb_one] using hsum
        simp [hm0, hb_one, hy0]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha_one : a = 1 := by simpa using hab
          have hx0 : x = 0 := by simpa [ha_one] using hsum
          simp [hm0, ha_one, hx0]
        · have hax := mul_nonneg ha hx.1
          have hby := mul_nonneg hb hy.1
          have hx0 : x = 0 := (mul_eq_zero.mp (show a * x = 0 by linarith)).resolve_left
            ha_pos.ne'
          have hy0 : y = 0 := (mul_eq_zero.mp (show b * y = 0 by linarith)).resolve_left
            hb_pos.ne'
          simp [hm0, hx0, hy0, ← add_mul, hab]
    · -- At one, the weighted distances to the endpoint sum to zero.
      have hsum : a * x + b * y = 1 := hm1
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_one : b = 1 := by simpa using hab
        have hy1 : y = 1 := by simpa [hb_one] using hsum
        simp [hm1, hb_one, hy1]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha_one : a = 1 := by simpa using hab
          have hx1 : x = 1 := by simpa [ha_one] using hsum
          simp [hm1, ha_one, hx1]
        · have hdist : a * (1 - x) + b * (1 - y) = 0 := by
            rw [mul_sub, mul_sub, mul_one, mul_one]
            linarith
          have hax := mul_nonneg ha (sub_nonneg.mpr hx.2)
          have hby := mul_nonneg hb (sub_nonneg.mpr hy.2)
          have hx1 : x = 1 := (sub_eq_zero.mp
            ((mul_eq_zero.mp (show a * (1 - x) = 0 by linarith)).resolve_left ha_pos.ne')).symm
          have hy1 : y = 1 := (sub_eq_zero.mp
            ((mul_eq_zero.mp (show b * (1 - y) = 0 by linarith)).resolve_left hb_pos.ne')).symm
          simp [hm1, hx1, hy1, ← add_mul, hab]

/-- On the closed unit interval, composing a convex function with an outer function that is
convex on a set containing its image and monotone on its image preserves convexity. -/
private lemma convex_on_Icc_comp_of_monotoneOn_image {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hφ : ConvexOn ℝ I φ)
    (hφ_mono : MonotoneOn φ (g '' Set.Icc (0 : ℝ) 1))
    (himage : g '' Set.Icc (0 : ℝ) 1 ⊆ I) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (φ ∘ g) := by
  -- Endpoint jumps can give a nonconvex image on the closed interval. The interior image
  -- is an interval, which allows the two cases below.
  rcases interior_image_subsingleton_or_exists_lt (g := g) with hsub | ⟨u, v, hu, hv, huv⟩
  · -- The degenerate interior-image branch is now closed directly.
    exact convex_on_Icc_comp_of_monotoneOn_image_of_subsingleton_Ioo_image hg hφ hφ_mono himage
      hsub
  · -- An ordered interior pair gives monotonicity on the right tail.
    exact convex_on_Icc_comp_of_monotoneOn_image_of_strict_pair hg hφ hφ_mono himage hu hv huv

/-- If `ψ` is convex on `domψ`, `φ` is convex on a set `I` containing `ψ '' domψ`,
and `φ` is nondecreasing on `ψ '' domψ`, then `φ ∘ ψ` is convex on `domψ`. -/
public theorem comp_of_monotoneOn_image
    (hφ : ConvexOn ℝ I φ) (hψ : ConvexOn ℝ domψ ψ)
    (hφ_mono : MonotoneOn φ (ψ '' domψ)) (himage : ψ '' domψ ⊆ I) :
    ConvexOn ℝ domψ (φ ∘ ψ) := by
  refine ⟨hψ.1, ?_⟩
  intro x hx y hy a b ha hb hab
  let g : ℝ → ℝ := fun t ↦ ψ ((1 - t) • x + t • y)
  have hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
    segment_restriction_convexOn_Icc hψ hx hy
  have hsegment_image : g '' Set.Icc (0 : ℝ) 1 ⊆ ψ '' domψ := by
    intro r hr
    rcases hr with ⟨t, ht, rfl⟩
    exact segment_value_mem_image hψ hx hy ht
  have hg_image : g '' Set.Icc (0 : ℝ) 1 ⊆ I := by
    intro r hr
    exact himage (hsegment_image hr)
  have hmono_g : MonotoneOn φ (g '' Set.Icc (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact hφ_mono (hsegment_image hu) (hsegment_image hv) huv
  have hcomp : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (φ ∘ g) :=
    convex_on_Icc_comp_of_monotoneOn_image hg hφ hmono_g hg_image
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_rfl
    · norm_num
  have hone_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · norm_num
    · exact le_rfl
  have hseg := hcomp.2 hzero_mem hone_mem ha hb hab
  have hba : 1 - b = a := by linarith
  -- The convex combination of 0 and 1 is b, and the segment endpoints are x and y.
  simpa [g, Function.comp_apply, smul_eq_mul, hba] using hseg

end ConvexOn

namespace ERealFunction

universe u

variable {H : Type u}

/-- The composition with the top extension is finite exactly when the inner value is finite and
its real value lies in the effective domain of the outer function. -/
private theorem mem_effective_domain_comp_extendTop_iff
    (f : H → Set.Ioi (⊥ : EReal)) (φ : ℝ → Set.Ioi (⊥ : EReal)) (x : H) :
    x ∈ effective_domain (fun z : H ↦ extendTop φ (f z)) ↔
      x ∈ effectiveDomain f ∧ (f x : EReal).toReal ∈ effectiveDomain φ := by
  constructor
  · intro hx
    have hcomp : extendTop φ (f x) < ⊤ := mem_effective_domain.mp hx
    -- Finiteness of the composition rules out the top branch of the inner function.
    have hfx : (f x : EReal) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro htop
      have hfx_top : f x = ⟨(⊤ : EReal), Set.mem_Ioi.mpr bot_lt_top⟩ := Subtype.ext htop
      rw [hfx_top, extendTop_apply_top] at hcomp
      exact lt_irrefl _ hcomp
    rw [extendTop_apply_of_lt_top φ hfx] at hcomp
    exact ⟨mem_effectiveDomain_iff.mpr hfx, mem_effectiveDomain_iff.mpr hcomp⟩
  · rintro ⟨hfx, hφx⟩
    apply mem_effective_domain.mpr
    rw [extendTop_apply_of_lt_top φ (mem_effectiveDomain_iff.mp hfx)]
    exact mem_effectiveDomain_iff.mp hφx

/-- Let `f : H → ]-∞,+∞]` and `φ : ℝ → ]-∞,+∞]` have convex real-height epigraphs.
If the convex hull of the real values attained by `f` lies in the effective domain of `φ`
and `φ` is nondecreasing on that hull, the composition with the extension of `φ` that sends
`+∞` to `+∞` also has a convex real-height epigraph. -/
public theorem convex_realEpigraph_comp_extendTop [AddCommGroup H] [Module ℝ H]
    (f : H → Set.Ioi (⊥ : EReal)) (φ : ℝ → Set.Ioi (⊥ : EReal))
    (hf : Convex ℝ (realEpigraph fun x : H ↦ (f x : EReal)))
    (hφ : Convex ℝ (realEpigraph fun t : ℝ ↦ (φ t : EReal)))
    (hdom : convexHull ℝ (realRange f) ⊆ effectiveDomain φ)
    (hmono : MonotoneOn (fun t ↦ (φ t : EReal)) (convexHull ℝ (realRange f))) :
    Convex ℝ (realEpigraph fun x : H ↦ extendTop φ (f x)) := by
  refine (convex_epigraph_iff_jensen_on_dom _).2 ?_
  intro x y hx hy α hα hα_lt_one
  have hx_fdom := ((mem_effective_domain_comp_extendTop_iff f φ x).1 hx).1
  have hy_fdom := ((mem_effective_domain_comp_extendTop_iff f φ y).1 hy).1
  have hx_finite := mem_effectiveDomain_iff.mp hx_fdom
  have hy_finite := mem_effectiveDomain_iff.mp hy_fdom
  let tx : ℝ := (f x : EReal).toReal
  let ty : ℝ := (f y : EReal).toReal
  let z : H := α • x + (1 - α) • y
  let tz : ℝ := (f z : EReal).toReal
  let s : ℝ := α * tx + (1 - α) * ty
  have htx : (tx : EReal) = (f x : EReal) :=
    EReal.coe_toReal (ne_of_lt hx_finite) (ne_of_gt (f x).property)
  have hty : (ty : EReal) = (f y : EReal) :=
    EReal.coe_toReal (ne_of_lt hy_finite) (ne_of_gt (f y).property)
  have hgx : extendTop φ (f x) = φ tx := extendTop_apply_of_lt_top φ hx_finite
  have hgy : extendTop φ (f y) = φ ty := extendTop_apply_of_lt_top φ hy_finite
  have hx_dom : x ∈ effective_domain (fun w : H ↦ (f w : EReal)) := hx_fdom
  have hy_dom : y ∈ effective_domain (fun w : H ↦ (f w : EReal)) := hy_fdom
  -- Jensen's inequality for `f` gives a real upper bound on its segment value.
  have hf_combo : (f z : EReal) ≤ (s : EReal) := by
    calc
      (f z : EReal) ≤ (α : EReal) * (f x : EReal) +
          (((1 - α : ℝ) : EReal) * (f y : EReal)) :=
        (convex_epigraph_iff_jensen_on_dom _).1 hf hx_dom hy_dom hα hα_lt_one
      _ = (s : EReal) := by
        rw [← htx, ← hty, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  have hz_finite : (f z : EReal) < ⊤ := lt_of_le_of_lt hf_combo (EReal.coe_lt_top s)
  have hgz : extendTop φ (f z) = φ tz := extendTop_apply_of_lt_top φ hz_finite
  have htx_hull : tx ∈ convexHull ℝ (realRange f) :=
    subset_convexHull ℝ (realRange f) ((mem_realRange_iff f tx).2 ⟨x, htx.symm⟩)
  have hty_hull : ty ∈ convexHull ℝ (realRange f) :=
    subset_convexHull ℝ (realRange f) ((mem_realRange_iff f ty).2 ⟨y, hty.symm⟩)
  have htz_hull : tz ∈ convexHull ℝ (realRange f) :=
    subset_convexHull ℝ (realRange f) ((mem_realRange_iff f tz).2
      ⟨z, (EReal.coe_toReal (ne_of_lt hz_finite) (ne_of_gt (f z).property)).symm⟩)
  have hs_hull : s ∈ convexHull ℝ (realRange f) := by
    simpa only [s, smul_eq_mul] using
      (convex_convexHull ℝ (realRange f)) htx_hull hty_hull hα.le
        (sub_nonneg.mpr hα_lt_one.le) (by linarith : α + (1 - α) = 1)
  have htz_le_s : tz ≤ s := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hf_combo (ne_of_gt (f z).property) (EReal.coe_ne_top s)
  have hxφ_dom : tx ∈ effective_domain (fun t : ℝ ↦ (φ t : EReal)) := hdom htx_hull
  have hyφ_dom : ty ∈ effective_domain (fun t : ℝ ↦ (φ t : EReal)) := hdom hty_hull
  have hφJ : (φ s : EReal) ≤ (α : EReal) * (φ tx : EReal) +
      (((1 - α : ℝ) : EReal) * (φ ty : EReal)) := by
    simpa only [s, smul_eq_mul] using
      (convex_epigraph_iff_jensen_on_dom _).1 hφ hxφ_dom hyφ_dom hα hα_lt_one
  -- Monotonicity on the hull transfers the inner bound before applying outer Jensen.
  calc
    extendTop φ (f z) = φ tz := hgz
    _ ≤ (φ s : EReal) := hmono htz_hull hs_hull htz_le_s
    _ ≤ (α : EReal) * (φ tx : EReal) + (((1 - α : ℝ) : EReal) * (φ ty : EReal)) := hφJ
    _ = (α : EReal) * extendTop φ (f x) +
        (((1 - α : ℝ) : EReal) * extendTop φ (f y)) := by
      rw [hgx, hgy]

end ERealFunction
