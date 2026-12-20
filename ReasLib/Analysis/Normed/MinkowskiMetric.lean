/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.Axioms
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Minkowski metrics and norms

A Minkowski metric on a real vector space is translation invariant and scales
linearly along affine segments. Evaluating a norm on differences gives such a
metric, and taking the distance to zero recovers the norm. These constructions
are inverse. A closed ball of positive radius is a translated dilate of the
unit ball of the recovered norm.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

@[expose] public section

/-- A Minkowski metric is a metric invariant under simultaneous translation and
homogeneous along affine segments. -/
def MinkowskiMetricAxioms {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ρ : E → E → ℝ) : Prop :=
  MetricAxioms ρ ∧
    (∀ x y z, ρ (x + z) (y + z) = ρ x y) ∧
      ∀ x y (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 → ρ x ((1 - r) • x + r • y) = r * ρ x y

/-- A norm function is nonnegative, vanishes exactly at zero, satisfies the
triangle inequality for addition, and is absolutely homogeneous. -/
def NormAxioms {E : Type*} [AddCommGroup E] [Module ℝ E] (k : E → ℝ) : Prop :=
  (∀ x, 0 ≤ k x) ∧ (∀ x, k x = 0 ↔ x = 0) ∧
    (∀ x y, k (x + y) ≤ k x + k y) ∧ ∀ x (r : ℝ), k (r • x) = |r| * k x

/-- The distance associated with a norm function evaluates that function at the difference. -/
def normDist {E : Type*} [Sub E] (k : E → ℝ) (x y : E) : ℝ :=
  k (x - y)

/-- The origin slice of a distance evaluates the distance from a point to zero. -/
def normAtZero {E : Type*} [Zero E] (ρ : E → E → ℝ) (x : E) : ℝ :=
  ρ x 0

/-- Translation invariance determines a distance from its values at the origin. -/
theorem eq_normDist_normAtZero {E : Type*} [AddCommGroup E] {ρ : E → E → ℝ}
    (htrans : ∀ x y z, ρ (x + z) (y + z) = ρ x y) :
    ∀ x y, ρ x y = normDist (normAtZero ρ) x y := by
  intro x y
  simpa [normDist, normAtZero, sub_eq_add_neg] using (htrans x y (-y)).symm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A norm induces a Minkowski metric by evaluation at the difference. -/
theorem NormAxioms.minkowskiMetricAxioms {k : E → ℝ} (hk : NormAxioms k) :
    MinkowskiMetricAxioms (normDist k) := by
  rcases hk with ⟨hnonneg, hzero, htriangle, hsmul⟩
  refine ⟨⟨?_, ?_, ?_, fun x y => hnonneg (x - y)⟩, ?_, ?_⟩
  · intro x y
    exact (hzero (x - y)).trans sub_eq_zero
  · intro x y
    change k (x - y) = k (y - x)
    have hxy : x - y = (-1 : ℝ) • (y - x) := by simp
    rw [hxy, hsmul]
    simp
  · intro x y z
    simpa only [normDist, sub_add_sub_cancel] using htriangle (x - y) (y - z)
  · intro x y z
    simp [normDist, add_sub_add_right_eq_sub]
  · intro x y r hr
    have hsub : x - ((1 - r) • x + r • y) = r • (x - y) := by
      simpa only [AffineMap.lineMap_apply_module, vsub_eq_sub] using
        (AffineMap.left_vsub_lineMap x y r)
    simp only [normDist, hsub, hsmul, abs_of_nonneg hr.1]

/-- The origin slice of a Minkowski metric is homogeneous for scalars in `[0,1]`. -/
private theorem normAtZero_smul_Icc {ρ : E → E → ℝ} (hρ : MinkowskiMetricAxioms ρ)
    (x : E) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    normAtZero ρ (r • x) = r * normAtZero ρ x := by
  have hseg : ρ 0 (r • x) = r * ρ 0 x := by simpa using hρ.2.2 0 x r hr
  calc
    normAtZero ρ (r • x) = ρ 0 (r • x) := hρ.1.comm _ _
    _ = r * ρ 0 x := hseg
    _ = r * normAtZero ρ x := congrArg (r * ·) (hρ.1.comm 0 x)

/-- The norm induced by a Minkowski metric is even. -/
theorem MinkowskiMetricAxioms.normAtZero_neg {ρ : E → E → ℝ} (hρ : MinkowskiMetricAxioms ρ) :
    ∀ x, normAtZero ρ (-x) = normAtZero ρ x := by
  intro x
  have htrans : ρ 0 x = ρ (-x) 0 := by simpa using hρ.2.1 (-x) 0 x
  exact htrans.symm.trans (hρ.1.comm 0 x)

/-- The norm induced by a Minkowski metric is homogeneous for nonnegative scalars. -/
theorem MinkowskiMetricAxioms.normAtZero_smul_nonneg {ρ : E → E → ℝ}
    (hρ : MinkowskiMetricAxioms ρ) :
    ∀ x r, 0 ≤ r → normAtZero ρ (r • x) = r * normAtZero ρ x := by
  intro x r hr
  by_cases hle : r ≤ 1
  · exact normAtZero_smul_Icc hρ x r ⟨hr, hle⟩
  · have hrgt : 1 < r := lt_of_not_ge hle
    have hrpos : 0 < r := zero_lt_one.trans hrgt
    have hrne : r ≠ 0 := hrpos.ne'
    have hIcc : r⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hr, (inv_le_one₀ hrpos).2 hrgt.le⟩
    have hseg := normAtZero_smul_Icc hρ (r • x) r⁻¹ hIcc
    have hscale : normAtZero ρ x = r⁻¹ * normAtZero ρ (r • x) := by
      simpa [smul_smul, hrne] using hseg
    simpa [mul_assoc, hrne] using (congrArg (r * ·) hscale).symm

/-- The distance to the origin in a Minkowski metric satisfies the norm axioms. -/
theorem MinkowskiMetricAxioms.normAxioms {ρ : E → E → ℝ} (hρ : MinkowskiMetricAxioms ρ) :
    NormAxioms (normAtZero ρ) := by
  refine ⟨fun x => hρ.1.nonneg x 0, fun x => hρ.1.eq_zero_iff x 0, ?_, ?_⟩
  · intro x y
    have htrans : ρ (x + y) y = ρ x 0 := by simpa using hρ.2.1 x 0 y
    simpa only [normAtZero, htrans] using hρ.1.triangle (x + y) y 0
  · intro x r
    by_cases hr : 0 ≤ r
    · simpa only [abs_of_nonneg hr] using hρ.normAtZero_smul_nonneg x r hr
    · have hr' : r < 0 := lt_of_not_ge hr
      calc
        normAtZero ρ (r • x) = normAtZero ρ ((-r) • x) := by
          simpa only [neg_smul, neg_neg] using hρ.normAtZero_neg ((-r) • x)
        _ = |r| * normAtZero ρ x := by
          rw [abs_of_neg hr']
          exact hρ.normAtZero_smul_nonneg x (-r) (neg_nonneg.mpr hr'.le)

/-- Norm functions correspond to Minkowski metrics by evaluation at differences,
with inverse given by distance to the origin. -/
def normMinkowskiMetricEquiv :
    {k : E → ℝ // NormAxioms k} ≃ {ρ : E → E → ℝ // MinkowskiMetricAxioms ρ} where
  toFun k := ⟨normDist k.1, k.2.minkowskiMetricAxioms⟩
  invFun ρ := ⟨normAtZero ρ.1, ρ.2.normAxioms⟩
  left_inv k := Subtype.ext (funext fun x => by simp [normDist, normAtZero])
  right_inv ρ := Subtype.ext (funext fun x => funext fun y =>
    (eq_normDist_normAtZero ρ.2.2.1 x y).symm)

/-- The metric corresponding to a norm evaluates the norm at the difference. -/
theorem normMinkowskiMetricEquiv_apply_val (k : {k : E → ℝ // NormAxioms k}) :
    (normMinkowskiMetricEquiv k).1 = normDist k.1 := rfl

/-- The norm corresponding to a Minkowski metric evaluates the distance to zero. -/
theorem normMinkowskiMetricEquiv_symm_apply_val
    (ρ : {ρ : E → E → ℝ // MinkowskiMetricAxioms ρ}) :
    (normMinkowskiMetricEquiv.symm ρ).1 = normAtZero ρ.1 := rfl

/-- A positive-radius closed ball for a norm is a translate of a dilate
of the unit sublevel set. -/
theorem NormAxioms.closedBall_eq_image_add_smul {k : E → ℝ} {C : Set E}
    (hk : NormAxioms k) (hC : {x | k x ≤ 1} = C) :
    ∀ x : E, ∀ ε : ℝ, 0 < ε →
      {y | normDist k x y ≤ ε} = (fun c => x + ε • c) '' C := by
  have hCmem (c : E) : c ∈ C ↔ k c ≤ 1 := by rw [← hC]; rfl
  intro x ε hε
  ext y
  constructor
  · intro hy
    have hy' : k (y - x) ≤ ε := by
      change normDist k x y ≤ ε at hy
      rw [hk.minkowskiMetricAxioms.1.comm x y] at hy
      exact hy
    let c := ε⁻¹ • (y - x)
    have hc : k c ≤ 1 := by
      change k (ε⁻¹ • (y - x)) ≤ 1
      rw [hk.2.2.2, abs_of_nonneg (inv_nonneg.mpr hε.le)]
      simpa [hε.ne'] using mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hε.le)
    have hscale : ε • c = y - x := by simp [c, smul_smul, hε.ne']
    refine ⟨c, (hCmem c).2 hc, ?_⟩
    change x + ε • c = y
    rw [hscale, add_comm x, sub_add_cancel]
  · rintro ⟨c, hc, rfl⟩
    change k (x - (x + ε • c)) ≤ ε
    rw [← neg_sub, add_sub_cancel_left, ← neg_smul, hk.2.2.2, abs_neg, abs_of_pos hε]
    simpa using mul_le_mul_of_nonneg_left ((hCmem c).1 hc) hε.le

end
