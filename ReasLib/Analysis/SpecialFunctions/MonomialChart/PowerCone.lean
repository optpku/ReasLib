/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.MonomialChart
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
# Monomial charts for ordered power cones

For positive real exponents `a` and `b`, the nonnegative region
`y ^ b ≤ x ^ a` is parametrized by `x = s ^ a⁻¹` and
`y = (s * v) ^ b⁻¹`, with `s ≥ 0` and `v ∈ [0, 1]`.
This substitution gives a monomial cube chart on two distinct coordinates.
Its linear exponent map combines both exponents in the radial coordinate and
rescales the second exponent in the ratio coordinate. Every cube point
satisfying the cone inequality has a cube preimage, including the vertex.
-/

public section

namespace Real

/-- Ramification and the product substitution parametrize
the nonnegative power cone `y ^ b ≤ x ^ a`, including its vertex. -/
lemma ordered_power_cone_iff {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 ≤ x ∧ 0 ≤ y ∧ y ^ b ≤ x ^ a) ↔
      ∃ s ≥ (0 : ℝ), ∃ v ∈ Set.Icc (0 : ℝ) 1, x = s ^ a⁻¹ ∧ y = (s * v) ^ b⁻¹ := by
  constructor
  · rintro ⟨hx, hy, hxy⟩
    have hs := Real.rpow_nonneg hx a
    rcases hs.eq_or_lt with hzero | hpos
    · -- At the vertex no ratio is needed.
      have hyb : y ^ b = 0 := le_antisymm (hxy.trans_eq hzero.symm) (Real.rpow_nonneg hy b)
      have hx0 := (Real.rpow_eq_zero_iff_of_nonneg hx).mp hzero.symm
      have hy0 := (Real.rpow_eq_zero_iff_of_nonneg hy).mp hyb
      refine ⟨0, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · rw [hx0.1, Real.zero_rpow (inv_ne_zero ha.ne')]
      · rw [hy0.1, zero_mul, Real.zero_rpow (inv_ne_zero hb.ne')]
    · -- Off the vertex, the ratio is in the unit interval and recovers the second power.
      refine ⟨x ^ a, hs, y ^ b / x ^ a, ⟨div_nonneg (Real.rpow_nonneg hy _) hs,
        (div_le_one hpos).mpr hxy⟩, (Real.rpow_rpow_inv hx ha.ne').symm, ?_⟩
      rw [mul_div_cancel₀ _ hpos.ne', Real.rpow_rpow_inv hy hb.ne']
  · rintro ⟨s, hs, v, hv, rfl, rfl⟩
    -- Taking the defining powers reduces the cone constraint to `v ≤ 1`.
    refine ⟨Real.rpow_nonneg hs _, Real.rpow_nonneg (mul_nonneg hs hv.1) _, ?_⟩
    rw [Real.rpow_inv_rpow hs ha.ne', Real.rpow_inv_rpow (mul_nonneg hs hv.1) hb.ne']
    exact mul_le_of_le_one_right hs hv.2

/-- Pulling a monomial back through the ordered power
blow-up transforms its exponents by a nonnegative linear substitution. -/
lemma ordered_power_cone_monomial {a b s v i j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (s ^ a⁻¹) ^ i * ((s * v) ^ b⁻¹) ^ j =
      s ^ (a⁻¹ * i + b⁻¹ * j) * v ^ (b⁻¹ * j) := by
  -- At zero the exponent-addition identity needs a no-cancellation condition.
  rw [← Real.rpow_mul hs, ← Real.rpow_mul (mul_nonneg hs hv), Real.mul_rpow hs hv,
    Real.rpow_add_of_nonneg hs (mul_nonneg (inv_nonneg.mpr ha) hi)
      (mul_nonneg (inv_nonneg.mpr hb) hj), mul_assoc]

end Real

namespace MonomialCubeChart

variable {ι : Type*} [DecidableEq ι]

/-- The coordinate substitution on a closed power cone. -/
@[expose] noncomputable def cone_param (i j : ι) (a b : ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  if k = i then x i ^ a⁻¹ else if k = j then (x i * x j) ^ b⁻¹ else x k

/-- The two modified exponents under the power cone substitution. -/
@[expose] noncomputable def cone_exponent (i j : ι) (a b : ℝ) (e : ι → ℝ) (k : ι) : ℝ :=
  if k = i then a⁻¹ * e i + b⁻¹ * e j else if k = j then b⁻¹ * e j else e k

/-- The cone exponent substitution is additive. -/
private lemma cone_exponent_add (i j : ι) (a b : ℝ) (u v : ι → ℝ) :
    cone_exponent i j a b (u + v) = cone_exponent i j a b u + cone_exponent i j a b v := by
  -- Only the radial row involves two components.
  ext k
  by_cases hi : k = i
  · simp only [cone_exponent, Pi.add_apply, hi, ite_true, mul_add]
    ac_rfl
  · simp only [cone_exponent, Pi.add_apply, hi, ite_false, mul_add]
    split <;> rfl

/-- The cone exponent substitution commutes with scalar multiplication. -/
private lemma cone_exponent_smul (i j : ι) (a b t : ℝ) (u : ι → ℝ) :
    cone_exponent i j a b (t • u) = t • cone_exponent i j a b u := by
  -- Distribute in the radial row and commute the scalar past the weights.
  ext k
  by_cases hi : k = i
  · simp only [cone_exponent, Pi.smul_apply, smul_eq_mul, hi, ite_true]
    ring
  · by_cases hj : k = j
    · have hji : j ≠ i := fun h ↦ hi (hj.trans h)
      simp only [cone_exponent, Pi.smul_apply, smul_eq_mul, hj, hji, ite_false, ite_true]
      ring
    · simp only [cone_exponent, Pi.smul_apply, hi, hj, ite_false]

/-- The linear exponent map of a power cone. -/
@[expose] noncomputable def cone_pullback (i j : ι) (a b : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := cone_exponent i j a b
  map_add' := by exact cone_exponent_add i j a b
  map_smul' := by exact cone_exponent_smul i j a b

/-- The power cone substitution is continuous at the closed faces too. -/
private lemma continuous_cone_param (i j : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (cone_param i j a b) := by
  -- Each component uses only multiplication and a nonnegative power.
  refine continuous_pi fun k ↦ ?_
  by_cases hi : k = i
  · simpa only [cone_param, hi, ite_true] using
      (continuous_apply i).rpow_const (p := a⁻¹) (fun _ ↦ Or.inr (inv_nonneg.mpr ha.le))
  · by_cases hj : k = j
    · have hji : j ≠ i := fun h ↦ hi (hj.trans h)
      have hprod : Continuous (fun x : ι → ℝ ↦ x i * x j) :=
        (continuous_apply i).mul (continuous_apply j)
      simpa only [cone_param, hji, hj, ite_false, ite_true] using
        hprod.rpow_const (p := b⁻¹) (fun _ ↦ Or.inr (inv_nonneg.mpr hb.le))
    · simpa only [cone_param, hi, hj, ite_false] using (continuous_apply k :
        Continuous (fun x : ι → ℝ ↦ x k))

/-- The power cone substitution maps the closed unit cube to itself. -/
private lemma mapsTo_cone_param (i j : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.MapsTo (cone_param i j a b) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  -- Products in the unit interval stay in that interval, as do positive powers.
  have hp (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 ≤ c) :
      z ^ c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hz.1 _, Real.rpow_le_one hz.1 hz.2 hc⟩
  have hprod : x i * x j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hx.1 i) (hx.1 j), (mul_le_of_le_one_right (hx.1 i) (hx.2 j)).trans (hx.2 i)⟩
  have hk (k : ι) : cone_param i j a b x k ∈ Set.Icc (0 : ℝ) 1 := by
    unfold cone_param
    split
    · exact hp _ ⟨hx.1 i, hx.2 i⟩ _ (inv_nonneg.mpr ha.le)
    · split
      · exact hp _ hprod _ (inv_nonneg.mpr hb.le)
      · exact ⟨hx.1 k, hx.2 k⟩
  exact ⟨fun k ↦ (hk k).1, fun k ↦ (hk k).2⟩

/-- Positive cone weights preserve coordinatewise order. -/
private lemma monotone_cone_pullback (i j : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Monotone (cone_pullback i j a b) := by
  intro u v huv k
  -- Compare each weighted component separately.
  change cone_exponent i j a b u k ≤ cone_exponent i j a b v k
  have hi := mul_le_mul_of_nonneg_left (huv i) (inv_nonneg.mpr ha.le)
  have hj := mul_le_mul_of_nonneg_left (huv j) (inv_nonneg.mpr hb.le)
  unfold cone_exponent
  split
  · exact add_le_add hi hj
  · split
    · exact hj
    · exact huv k

/-- The ratio exponent determines the old ratio exponent,
after which the radial row determines the old radial exponent. -/
private lemma injective_cone_pullback {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : Function.Injective (cone_pullback i j a b) := by
  intro u v huv
  have hk (k : ι) : cone_exponent i j a b u k = cone_exponent i j a b v k :=
    congrFun huv k
  -- Solve the triangular system from its ratio row upwards.
  have hj : u j = v j := by
    have he := hk j
    simp only [cone_exponent, Ne.symm hij, ite_false, ite_true] at he
    exact mul_left_cancel₀ (inv_ne_zero hb.ne') he
  have hi : u i = v i := by
    have he := hk i
    simp only [cone_exponent, ite_true, hj, add_left_inj] at he
    exact mul_left_cancel₀ (inv_ne_zero ha.ne') he
  ext k
  by_cases hki : k = i
  · exact hki.symm ▸ hi
  · by_cases hkj : k = j
    · exact hkj.symm ▸ hj
    · simpa only [cone_exponent, hki, hkj, ite_false] using hk k

/-- Pull back a whole monomial by isolating the two modified factors. -/
private lemma monomial_cone_param [Fintype ι] {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {x e : ι → ℝ} (hx : x ∈ Set.Icc 0 1) (he : 0 ≤ e) :
    (∏ k, cone_param i j a b x k ^ e k) = ∏ k, x k ^ cone_pullback i j a b e k := by
  let f := fun k ↦ cone_param i j a b x k ^ e k
  let g := fun k ↦ x k ^ cone_exponent i j a b e k
  change (∏ k, f k) = ∏ k, g k
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  have splitProd (h : ι → ℝ) : (∏ k, h k) =
      (h i * h j) * ∏ k ∈ (Finset.univ.erase i).erase j, h k := by
    rw [← Finset.mul_prod_erase _ h hi, ← Finset.mul_prod_erase _ h hj, mul_assoc]
  rw [splitProd f, splitProd g]
  congr 1
  · -- Use the two-variable formula, valid even on zero faces.
    simpa only [f, g, cone_param, cone_exponent, Ne.symm hij, ite_true, ite_false] using
      Real.ordered_power_cone_monomial ha.le hb.le (hx.1 i) (hx.1 j) (he i) (he j)
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [f, g, cone_param, cone_exponent, (Finset.mem_erase.mp hk).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, ite_false]

/-- The chart of the cone `x j ^ b ≤ x i ^ a` in the closed cube. -/
@[expose] noncomputable def cone [Fintype ι] {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    MonomialCubeChart ι where
  param := cone_param i j a b
  pullback := cone_pullback i j a b
  continuous_param := by exact continuous_cone_param i j ha hb
  mapsTo_cube := by exact mapsTo_cone_param i j ha hb
  monotone_pullback := by exact monotone_cone_pullback i j ha hb
  injective_pullback := by exact injective_cone_pullback hij ha hb
  monomial := by exact monomial_cone_param hij ha hb

/-- Points of the closed power cone have preimages in the cube. -/
lemma exists_cone_preimage [Fintype ι] {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {x : ι → ℝ} (hx : x ∈ Set.Icc 0 1) (h : x j ^ b ≤ x i ^ a) :
    ∃ y ∈ Set.Icc 0 1, (cone hij ha hb).param y = x := by
  obtain ⟨s, hs, v, hv, hi, hj⟩ := (Real.ordered_power_cone_iff ha hb).mp ⟨hx.1 i, hx.1 j, h⟩
  -- The radial coordinate is bounded because it is the old coordinate to a positive power.
  have hsEq : s = x i ^ a := by rw [hi, Real.rpow_inv_rpow hs ha.ne']
  have hsOne : s ≤ 1 := hsEq.trans_le (Real.rpow_le_one (hx.1 i) (hx.2 i) ha.le)
  let y := fun k ↦ if k = i then s else if k = j then v else x k
  have hy (k : ι) : y k ∈ Set.Icc (0 : ℝ) 1 := by
    unfold y
    split
    · exact ⟨hs, hsOne⟩
    · split
      · exact hv
      · exact ⟨hx.1 k, hx.2 k⟩
  refine ⟨y, ⟨fun k ↦ (hy k).1, fun k ↦ (hy k).2⟩, ?_⟩
  funext k
  by_cases hki : k = i
  · subst k
    simpa only [cone, cone_param, y, ite_true] using hi.symm
  · by_cases hkj : k = j
    · subst k
      simpa only [cone, cone_param, y, hki, ite_false, ite_true] using hj.symm
    · simp only [cone, cone_param, y, hki, hkj, ite_false]

end MonomialCubeChart
