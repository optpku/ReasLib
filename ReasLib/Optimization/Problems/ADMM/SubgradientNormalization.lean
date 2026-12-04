/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Convex.ClosedProperFunction
public import ReasLib.Optimization.Problems.ADMM.MatrixProblem
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Centering objectives at supporting subgradients

Translating a finite supported point to the origin and subtracting its supporting
affine function gives a nonnegative objective with value and subgradient zero at the
origin. The transformation translates the entire subgradient graph by the anchor
point and its subgradient. Reflection negates both graph coordinates. Both
transformations preserve closed proper convexity under the stated hypotheses.
-/

@[expose] public section

namespace ADMM.ConvergenceProof

/-- Translate the objective by `xStar` and subtract the real affine term
`(f xStar).toReal + dotProduct pStar x`. At a finite graph point with normal
`pStar` this subtracts its supporting plane. The real affine term is defined
for arbitrary anchors, even when the objective takes an infinite value. -/
noncomputable def normalizedObjective {m : ℕ} (f : (Fin m → ℝ) → EReal)
    (xStar pStar : Fin m → ℝ) (x : Fin m → ℝ) : EReal :=
  f (x + xStar) + ((-(f xStar).toReal - dotProduct pStar x : ℝ) : EReal)

/-- The affine tilt evaluates to zero at the translated origin when `pStar`
is a supporting subgradient at the finite point `xStar`. -/
theorem normalizedObjective_zero {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {xStar pStar : Fin m → ℝ} (hStar : IsSubgradientAt f pStar xStar) :
    normalizedObjective f xStar pStar 0 = 0 := by
  obtain ⟨c, hc, _⟩ := hStar
  simp only [normalizedObjective, zero_add, dotProduct_zero, sub_zero, hc,
    EReal.toReal_coe, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

/-- Translation and affine tilt preserve supporting subgradients, with their
positions and normals translated by the chosen graph point. -/
theorem subgradient_normalized {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (xStar pStar : Fin m → ℝ)
    {x p : Fin m → ℝ} (hx : IsSubgradientAt f p x) :
    IsSubgradientAt (normalizedObjective f xStar pStar) (p - pStar) (x - xStar) := by
  obtain ⟨cx, hcx, hs⟩ := hx
  have hvalue : normalizedObjective f xStar pStar (x - xStar) =
      ((cx - (f xStar).toReal - dotProduct pStar (x - xStar) : ℝ) : EReal) := by
    simp only [normalizedObjective, sub_add_cancel, hcx, ← EReal.coe_add]
    congr 1
    ring
  refine ⟨cx - (f xStar).toReal - dotProduct pStar (x - xStar), hvalue, ?_⟩
  intro y
  by_cases hy : f (y + xStar) = ⊤
  · simp only [normalizedObjective, hy, EReal.top_add_coe, le_top]
  · have hyreal : f (y + xStar) = ((f (y + xStar)).toReal : EReal) :=
      (EReal.coe_toReal hy (hf.ne_bot _)).symm
    have h := hs (y + xStar)
    rw [hcx, hyreal, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [hvalue, normalizedObjective, hyreal, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    simp only [sub_dotProduct, dotProduct_add, dotProduct_sub] at h ⊢
    linarith

/-- The chosen KKT supporting plane becomes the zero subgradient at the origin. -/
theorem subgradient_normalized_zero {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) {xStar pStar : Fin m → ℝ}
    (hStar : IsSubgradientAt f pStar xStar) :
    IsSubgradientAt (normalizedObjective f xStar pStar) 0 0 := by
  simpa only [sub_self] using subgradient_normalized hf xStar pStar hStar

/-- Reflecting the argument sends a supported position `x` and its normal
`p` to `-x` and `-p` using only the subgradient hypothesis. -/
theorem subgradient_reflected {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x p : Fin m → ℝ} (hx : IsSubgradientAt f p x) :
    IsSubgradientAt (fun y ↦ f (-y)) (-p) (-x) := by
  obtain ⟨c, hc, hs⟩ := hx
  refine ⟨c, by simpa only [neg_neg] using hc, ?_⟩
  intro y
  have h := hs (-y)
  have hdot : dotProduct (-p) (y - -x) = dotProduct p (-y - x) := by
    simp only [neg_dotProduct, dotProduct_sub, dotProduct_neg]
    ring
  simpa only [neg_neg, hdot] using h

/-- Real epigraph heights of the normalized objective are affine pullbacks of
heights of the original objective. -/
theorem normalizedObjective_le_coe_iff {m : ℕ} (f : (Fin m → ℝ) → EReal)
    (xStar pStar x : Fin m → ℝ) (t : ℝ) :
    normalizedObjective f xStar pStar x ≤ (t : EReal) ↔
      f (x + xStar) ≤ ((t + (f xStar).toReal + dotProduct pStar x : ℝ) : EReal) := by
  rw [normalizedObjective, ← EReal.le_sub_iff_add_le
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_sub]
  have heq : t - (-(f xStar).toReal - dotProduct pStar x) =
      t + (f xStar).toReal + dotProduct pStar x := by ring
  rw [heq]

/-- Translation and subtraction of a finite supporting plane preserve closed
proper convexity. -/
theorem normalizedObjective_closedProperConvex {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) {xStar pStar : Fin m → ℝ}
    (hStar : IsSubgradientAt f pStar xStar) :
    IsClosedProperConvex (normalizedObjective f xStar pStar) := by
  refine IsClosedProperConvex.ofEpigraph ?_ ?_ ?_ ?_
  · rw [convex_iff_add_mem]
    intro u hu v hv s t hs ht hst
    have hu' := (normalizedObjective_le_coe_iff f xStar pStar u.1 u.2).1 hu
    have hv' := (normalizedObjective_le_coe_iff f xStar pStar v.1 v.2).1 hv
    have huE : (u.1 + xStar, u.2 + (f xStar).toReal + dotProduct pStar u.1) ∈
        {z : (Fin m → ℝ) × ℝ | f z.1 ≤ (z.2 : EReal)} := hu'
    have hvE : (v.1 + xStar, v.2 + (f xStar).toReal + dotProduct pStar v.1) ∈
        {z : (Fin m → ℝ) × ℝ | f z.1 ≤ (z.2 : EReal)} := hv'
    have h := hf.epigraph_convex huE hvE hs ht hst
    apply (normalizedObjective_le_coe_iff f xStar pStar _ _).2
    change f (s • (u.1 + xStar) + t • (v.1 + xStar)) ≤
      ((s * (u.2 + (f xStar).toReal + dotProduct pStar u.1) +
        t * (v.2 + (f xStar).toReal + dotProduct pStar v.1) : ℝ) : EReal) at h
    have hx : s • (u.1 + xStar) + t • (v.1 + xStar) =
        (s • u.1 + t • v.1) + xStar := by
      calc
        _ = s • u.1 + t • v.1 + (s + t) • xStar := by module
        _ = _ := by rw [hst, one_smul]
    have ht' : s * (u.2 + (f xStar).toReal + dotProduct pStar u.1) +
        t * (v.2 + (f xStar).toReal + dotProduct pStar v.1) =
        (s * u.2 + t * v.2) + (f xStar).toReal +
          dotProduct pStar (s • u.1 + t • v.1) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith [congrArg (fun a : ℝ ↦ a * (f xStar).toReal) hst]
    rw [hx, ht'] at h
    exact h
  · have hepi : {z : (Fin m → ℝ) × ℝ |
        normalizedObjective f xStar pStar z.1 ≤ (z.2 : EReal)} =
        (fun z : (Fin m → ℝ) × ℝ ↦
          (z.1 + xStar, z.2 + (f xStar).toReal + dotProduct pStar z.1)) ⁻¹'
          {z : (Fin m → ℝ) × ℝ | f z.1 ≤ (z.2 : EReal)} := by
      ext z
      exact normalizedObjective_le_coe_iff f xStar pStar z.1 z.2
    rw [hepi]
    exact hf.epigraph_closed.preimage ((continuous_fst.add continuous_const).prodMk
      ((continuous_snd.add continuous_const).add (continuous_const.dotProduct continuous_fst)))
  · intro x
    exact EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot _, EReal.coe_ne_bot _⟩
  · obtain ⟨c, hc, _⟩ := subgradient_normalized_zero hf hStar
    exact ⟨0, by rw [hc]; exact EReal.coe_ne_top c⟩

/-- Reflection of the argument preserves closed proper convexity. -/
theorem reflectedObjective_closedProperConvex {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) : IsClosedProperConvex (fun x ↦ f (-x)) := by
  refine IsClosedProperConvex.ofEpigraph ?_ ?_ ?_ ?_
  · rw [convex_iff_add_mem]
    intro u hu v hv s t hs ht hst
    have huE : (-u.1, u.2) ∈ {z : (Fin m → ℝ) × ℝ | f z.1 ≤ (z.2 : EReal)} := hu
    have hvE : (-v.1, v.2) ∈ {z : (Fin m → ℝ) × ℝ | f z.1 ≤ (z.2 : EReal)} := hv
    have h := hf.epigraph_convex huE hvE hs ht hst
    change f (s • -u.1 + t • -v.1) ≤ ((s * u.2 + t * v.2 : ℝ) : EReal) at h
    change f (-(s • u.1 + t • v.1)) ≤ ((s * u.2 + t * v.2 : ℝ) : EReal)
    simpa only [smul_neg, neg_add] using h
  · exact hf.epigraph_closed.preimage (continuous_fst.neg.prodMk continuous_snd)
  · exact fun x ↦ hf.ne_bot (-x)
  · obtain ⟨x, hx⟩ := hf.exists_ne_top
    exact ⟨-x, by simpa only [neg_neg] using hx⟩

end ADMM.ConvergenceProof

namespace ERealConvex

/-- Evaluate the objective at `x₀ + x` and subtract the extended-real sum of its
value at `x₀` and the real dot product of `p` with `x`. If `p` is a subgradient
at the finite anchor `x₀`, the subtracted term is its supporting affine function. -/
noncomputable def centerAt {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x₀ p : Fin n → ℝ) : (Fin n → ℝ) → EReal :=
  fun x ↦ φ (x₀ + x) - (φ x₀ + ((dotProduct p x : ℝ) : EReal))

/-- A finite supporting value makes the literal subtraction formula equal to
its real affine normalization. -/
private lemma centerAt_eq_normalized {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x₀ p : Fin n → ℝ} (hp : ADMM.IsSubgradientAt φ p x₀) :
    centerAt φ x₀ p = ADMM.ConvergenceProof.normalizedObjective φ x₀ p := by
  obtain ⟨c, hc, _⟩ := hp
  funext x
  simp only [centerAt, ADMM.ConvergenceProof.normalizedObjective, hc,
    EReal.toReal_coe, ← EReal.coe_add, sub_eq_add_neg, ← EReal.coe_neg]
  congr 1
  · rw [add_comm x₀ x]
  · congr 1
    ring

/-- Evaluation formula for affine centering of an extended-real function. -/
theorem centerAt_apply {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x₀ p x : Fin n → ℝ) :
    centerAt φ x₀ p x =
      φ (x₀ + x) - (φ x₀ + ((dotProduct p x : ℝ) : EReal)) := by
  rfl

/-- Centering at a finite supported point gives value zero at the origin. -/
theorem centerAt_zero {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x₀ p : Fin n → ℝ} (hp : ADMM.IsSubgradientAt φ p x₀) :
    centerAt φ x₀ p 0 = 0 := by
  obtain ⟨c, hc, _⟩ := hp
  simp [centerAt, hc]

/-- Subtracting a supporting affine function makes the centered function nonnegative. -/
theorem centerAt_nonneg {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x₀ p : Fin n → ℝ} (hp : ADMM.IsSubgradientAt φ p x₀) (x : Fin n → ℝ) :
    0 ≤ centerAt φ x₀ p x := by
  obtain ⟨c, hc, hs⟩ := hp
  unfold centerAt
  rw [hc, ← EReal.coe_add]
  apply (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _))
    (Or.inr (EReal.coe_ne_bot _))).2
  simpa only [hc, add_sub_cancel_left, ← EReal.coe_add] using hs (x₀ + x)

/-- Affine centering preserves closed proper convexity at a supported point. -/
theorem centerAt_isClosedProperConvex {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x₀ p : Fin n → ℝ} (hφ : ADMM.IsClosedProperConvex φ)
    (hp : ADMM.IsSubgradientAt φ p x₀) :
    ADMM.IsClosedProperConvex (centerAt φ x₀ p) := by
  rw [centerAt_eq_normalized hp]
  exact ADMM.ConvergenceProof.normalizedObjective_closedProperConvex hφ hp

/-- Affine centering followed by reflection in the origin. -/
noncomputable def reflectedCenterAt {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x₀ p : Fin n → ℝ) : (Fin n → ℝ) → EReal :=
  fun x ↦ centerAt φ x₀ p (-x)

/-- Evaluation formula for reflected affine centering. -/
theorem reflectedCenterAt_apply {n : ℕ} (φ : (Fin n → ℝ) → EReal)
    (x₀ p x : Fin n → ℝ) :
    reflectedCenterAt φ x₀ p x =
      φ (x₀ - x) - (φ x₀ + ((dotProduct p (-x) : ℝ) : EReal)) := by
  rfl

/-- Reflected centering has value zero at the origin. -/
theorem reflectedCenterAt_zero {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x₀ p : Fin n → ℝ} (hp : ADMM.IsSubgradientAt φ p x₀) :
    reflectedCenterAt φ x₀ p 0 = 0 := by
  simpa only [reflectedCenterAt, neg_zero] using centerAt_zero hp

/-- Reflected centering remains nonnegative after subtracting a supporting affine function. -/
theorem reflectedCenterAt_nonneg {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x₀ p : Fin n → ℝ} (hp : ADMM.IsSubgradientAt φ p x₀) (x : Fin n → ℝ) :
    0 ≤ reflectedCenterAt φ x₀ p x := by
  exact centerAt_nonneg hp (-x)

/-- Reflection preserves closed proper convexity of an affine-centered function. -/
theorem reflectedCenterAt_isClosedProperConvex {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} {x₀ p : Fin n → ℝ}
    (hφ : ADMM.IsClosedProperConvex φ) (hp : ADMM.IsSubgradientAt φ p x₀) :
    ADMM.IsClosedProperConvex (reflectedCenterAt φ x₀ p) := by
  exact ADMM.ConvergenceProof.reflectedObjective_closedProperConvex
    (centerAt_isClosedProperConvex hφ hp)

/-- For a closed proper convex objective, centering at the supported point
`(x₀, p₀)` sends the graph point `(x, p)` to `(x - x₀, p - p₀)`. -/
theorem centerAt_subgradient {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : ADMM.IsClosedProperConvex φ) {x₀ p₀ x p : Fin n → ℝ}
    (h₀ : ADMM.IsSubgradientAt φ p₀ x₀) (hx : ADMM.IsSubgradientAt φ p x) :
    ADMM.IsSubgradientAt (centerAt φ x₀ p₀) (p - p₀) (x - x₀) := by
  rw [centerAt_eq_normalized h₀]
  exact ADMM.ConvergenceProof.subgradient_normalized hφ x₀ p₀ hx

end ERealConvex
