/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Convex.ClosedProperFunction
public import ReasLib.Optimization.Problems.ADMM.MatrixProblem
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Subgradient graphs in ADMM convergence

Supporting-plane inequalities imply monotonicity of the coordinate subgradient
relation. For a closed proper convex objective, limits of convergent graph
pairs remain on the graph. Support inequalities at the sequence and limit
points then give convergence of objective values along the graph. The module
also bounds gaps above supporting planes and shows that consensus KKT pairs
can exchange multipliers.
-/

public section

open Filter

namespace ADMM.ConvergenceProof

/-- The coordinate dot product is continuous along two convergent sequences. -/
theorem tendsto_dotProduct {m : ℕ} {x y : ℕ → Fin m → ℝ}
    {xBar yBar : Fin m → ℝ} (hx : Tendsto x atTop (nhds xBar))
    (hy : Tendsto y atTop (nhds yBar)) :
    Tendsto (fun k ↦ dotProduct (x k) (y k)) atTop (nhds (dotProduct xBar yBar)) := by
  exact (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
    (hx.prodMk_nhds hy)

/-- A supporting subgradient guarantees a finite objective value. -/
theorem subgradient_value_real {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x p : Fin m → ℝ} (h : IsSubgradientAt f p x) :
    f x = ((f x).toReal : EReal) := by
  obtain ⟨c, hc, _⟩ := h
  rw [hc, EReal.toReal_coe]

/-- At two graph points the extended-real support inequality has its usual
real-valued form, without requiring values outside the effective domain. -/
theorem subgradient_support_real {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x y p q : Fin m → ℝ} (hx : IsSubgradientAt f p x)
    (hy : IsSubgradientAt f q y) :
    (f x).toReal + dotProduct p (y - x) ≤ (f y).toReal := by
  obtain ⟨c, hc, hs⟩ := hx
  have h := hs y
  rw [hc, subgradient_value_real hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  simpa only [hc, EReal.toReal_coe] using h

/-- The graph of the subgradient relation is monotone. -/
theorem subgradient_monotone {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x y p q : Fin m → ℝ} (hx : IsSubgradientAt f p x)
    (hy : IsSubgradientAt f q y) :
    0 ≤ dotProduct (p - q) (x - y) := by
  have hxy := subgradient_support_real hx hy
  have hyx := subgradient_support_real hy hx
  simp only [sub_dotProduct, dotProduct_sub] at hxy hyx ⊢
  linarith

/-- Closedness of the epigraph passes convergent subgradient pairs to their
limit. The proof uses finite upper support planes, so it never assumes
continuity of the objective at a boundary point of its domain. -/
theorem subgradient_of_tendsto {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) {x p : ℕ → Fin m → ℝ} {xBar pBar : Fin m → ℝ}
    (hgraph : ∀ k, IsSubgradientAt f (p k) (x k))
    (hx : Tendsto x atTop (nhds xBar)) (hp : Tendsto p atTop (nhds pBar)) :
    IsSubgradientAt f pBar xBar := by
  -- For every fixed finite comparison point, the graph support planes bound
  -- the moving values from above by a convergent sequence of real heights.
  have hlimit (y : Fin m → ℝ) (c : ℝ) (hy : f y = (c : EReal)) :
      f xBar ≤ ((c - dotProduct pBar (y - xBar) : ℝ) : EReal) := by
    have hheight : Tendsto (fun k ↦ c - dotProduct (p k) (y - x k))
        atTop (nhds (c - dotProduct pBar (y - xBar))) :=
      tendsto_const_nhds.sub (tendsto_dotProduct hp (tendsto_const_nhds.sub hx))
    apply hf.epigraph_closed.mem_of_tendsto (hx.prodMk_nhds hheight)
    apply Eventually.of_forall
    intro k
    obtain ⟨ck, hck, hsupport⟩ := hgraph k
    have hineq := hsupport y
    rw [hck, hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    change f (x k) ≤ ((c - dotProduct (p k) (y - x k) : ℝ) : EReal)
    rw [hck, EReal.coe_le_coe_iff]
    linarith
  -- One finite comparison point rules out top at the limit.
  obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
  have hy₀real : f y₀ = ((f y₀).toReal : EReal) :=
    (EReal.coe_toReal hy₀ (hf.ne_bot y₀)).symm
  have hfinite : f xBar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hlimit y₀ (f y₀).toReal hy₀real)
  have hxreal : f xBar = ((f xBar).toReal : EReal) :=
    (EReal.coe_toReal hfinite (hf.ne_bot xBar)).symm
  refine ⟨(f xBar).toReal, hxreal, ?_⟩
  intro y
  by_cases hy : f y = ⊤
  · rw [hy]
    exact le_top
  · have hyreal : f y = ((f y).toReal : EReal) :=
      (EReal.coe_toReal hy (hf.ne_bot y)).symm
    have hineq := hlimit y (f y).toReal hyreal
    rw [hxreal, EReal.coe_le_coe_iff] at hineq
    rw [hxreal, hyreal, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Objective values converge along a convergent subgradient graph sequence.
Two support planes squeeze the values, which avoids a false global continuity
assumption for extended-real convex functions. -/
theorem subgradient_value_tendsto {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x p : ℕ → Fin m → ℝ} {xBar pBar : Fin m → ℝ}
    (hgraph : ∀ k, IsSubgradientAt f (p k) (x k))
    (hlimit : IsSubgradientAt f pBar xBar)
    (hx : Tendsto x atTop (nhds xBar)) (hp : Tendsto p atTop (nhds pBar)) :
    Tendsto (fun k ↦ (f (x k)).toReal) atTop (nhds (f xBar).toReal) := by
  have hlower : ∀ k, (f xBar).toReal + dotProduct pBar (x k - xBar) ≤
      (f (x k)).toReal := fun k ↦ subgradient_support_real hlimit (hgraph k)
  have hupper : ∀ k, (f (x k)).toReal ≤
      (f xBar).toReal - dotProduct (p k) (xBar - x k) := by
    intro k
    linarith [subgradient_support_real (hgraph k) hlimit]
  have hc : Tendsto (fun _ : ℕ ↦ (f xBar).toReal) atTop (nhds (f xBar).toReal) :=
    tendsto_const_nhds
  have hxc : Tendsto (fun _ : ℕ ↦ xBar) atTop (nhds xBar) := tendsto_const_nhds
  have hpc : Tendsto (fun _ : ℕ ↦ pBar) atTop (nhds pBar) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ hlower hupper
  · simpa only [sub_self, dotProduct_zero, add_zero] using
      hc.add (tendsto_dotProduct hpc (hx.sub hxc))
  · simpa only [sub_self, dotProduct_zero, sub_zero] using
      hc.sub (tendsto_dotProduct hp (hxc.sub hx))

/-- The same graph convergence gives convergence in the extended-real topology. -/
theorem subgradient_ereal_value_tendsto {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x p : ℕ → Fin m → ℝ} {xBar pBar : Fin m → ℝ}
    (hgraph : ∀ k, IsSubgradientAt f (p k) (x k))
    (hlimit : IsSubgradientAt f pBar xBar)
    (hx : Tendsto x atTop (nhds xBar)) (hp : Tendsto p atTop (nhds pBar)) :
    Tendsto (fun k ↦ f (x k)) atTop (nhds (f xBar)) := by
  have h := continuous_coe_real_ereal.continuousAt.tendsto.comp
    (subgradient_value_tendsto hgraph hlimit hx hp)
  simpa only [Function.comp_def, ← subgradient_value_real (hgraph _),
    ← subgradient_value_real hlimit] using h

/-- The real affine tilt uses the totalized real values of the objective at the evaluation
point and the reference point. At finite graph points it measures the objective excess over
the affine plane through the reference value with slope given by the reference vector. -/
@[expose] noncomputable def tiltedValue {m : ℕ} (f : (Fin m → ℝ) → EReal)
    (xStar pStar x : Fin m → ℝ) : ℝ :=
  (f x).toReal - (f xStar).toReal - dotProduct pStar (x - xStar)

/-- A subgradient support plane at the reference graph point bounds the tilted value
at every subgradient graph point below by zero. -/
theorem tiltedValue_nonneg {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {xStar pStar x p : Fin m → ℝ}
    (hStar : IsSubgradientAt f pStar xStar) (hx : IsSubgradientAt f p x) :
    0 ≤ tiltedValue f xStar pStar x := by
  have h := subgradient_support_real hStar hx
  dsimp only [tiltedValue]
  linarith

/-- The support inequality from a graph point to the reference graph point bounds
the tilted value above by the dot product of the translated subgradient and point. -/
theorem tiltedValue_le_pairing {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {xStar pStar x p : Fin m → ℝ}
    (hStar : IsSubgradientAt f pStar xStar) (hx : IsSubgradientAt f p x) :
    tiltedValue f xStar pStar x ≤ dotProduct (p - pStar) (x - xStar) := by
  have h := subgradient_support_real hx hStar
  simp only [dotProduct_sub] at h
  simp only [tiltedValue, sub_dotProduct, dotProduct_sub]
  linarith

/-- Under a common translation and affine tilt, the directed support inequality bounds
the tilted value at the second graph point minus that at the first by the dot product
of the second tilted subgradient with the displacement between the translated points. -/
theorem tiltedValue_support {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (xStar pStar : Fin m → ℝ) {x y p q : Fin m → ℝ}
    (hx : IsSubgradientAt f p x) (hy : IsSubgradientAt f q y) :
    tiltedValue f xStar pStar y - tiltedValue f xStar pStar x ≤
      dotProduct (q - pStar) ((y - xStar) - (x - xStar)) := by
  have h := subgradient_support_real hy hx
  simp only [dotProduct_sub] at h
  simp only [tiltedValue, sub_dotProduct, dotProduct_sub]
  linarith

/-- The tilted values tend to zero when the points and subgradients of a sequence
of graph pairs converge to the reference graph pair. -/
theorem tiltedValue_tendsto_zero {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {xStar pStar : Fin m → ℝ} {x p : ℕ → Fin m → ℝ}
    (hStar : IsSubgradientAt f pStar xStar)
    (hgraph : ∀ k, IsSubgradientAt f (p k) (x k))
    (hx : Tendsto x atTop (nhds xStar)) (hp : Tendsto p atTop (nhds pStar)) :
    Tendsto (fun k ↦ tiltedValue f xStar pStar (x k)) atTop (nhds 0) := by
  apply squeeze_zero (fun k ↦ tiltedValue_nonneg hStar (hgraph k))
    (fun k ↦ tiltedValue_le_pairing hStar (hgraph k))
  have hxc : Tendsto (fun _ : ℕ ↦ xStar) atTop (nhds xStar) := tendsto_const_nhds
  have hpc : Tendsto (fun _ : ℕ ↦ pStar) atTop (nhds pStar) := tendsto_const_nhds
  simpa only [sub_self, dotProduct_zero] using
    tendsto_dotProduct (hp.sub hpc) (hx.sub hxc)

/-- When points and subgradients converge to a reference subgradient graph pair, the
extended-real gap above its supporting affine plane tends to zero by the real tilt squeeze. -/
theorem tiltedERealValue_tendsto_zero {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {xStar pStar : Fin m → ℝ} {x p : ℕ → Fin m → ℝ}
    (hStar : IsSubgradientAt f pStar xStar)
    (hgraph : ∀ k, IsSubgradientAt f (p k) (x k))
    (hx : Tendsto x atTop (nhds xStar)) (hp : Tendsto p atTop (nhds pStar)) :
    Tendsto (fun k ↦ f (x k) - f xStar -
      ((dotProduct pStar (x k - xStar) : ℝ) : EReal)) atTop (nhds 0) := by
  have h : Tendsto (fun k ↦ (tiltedValue f xStar pStar (x k) : EReal)) atTop (nhds 0) := by
    simpa only [Function.comp_def, EReal.coe_zero] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (tiltedValue_tendsto_zero hStar hgraph hx hp)
  apply h.congr
  intro k
  rw [tiltedValue, EReal.coe_sub, EReal.coe_sub,
    ← subgradient_value_real (hgraph k), ← subgradient_value_real hStar]

end ADMM.ConvergenceProof

namespace ADMM.IsSubgradientAt

open ADMM.ConvergenceProof (subgradient_support_real subgradient_value_real)

/-- Two KKT pairs of a consensus problem can exchange multipliers: all primal
solutions share every optimal supporting multiplier. -/
lemma consensus_mix {m : ℕ} {f g : (Fin m → ℝ) → EReal}
    {q v u q' v' u' : Fin m → ℝ}
    (hfeas : q + v = 0) (hfeas' : q' + v' = 0)
    (hf : IsSubgradientAt f (-u) q) (hg : IsSubgradientAt g (-u) v)
    (hf' : IsSubgradientAt f (-u') q') (hg' : IsSubgradientAt g (-u') v') :
    IsSubgradientAt f (-u') q ∧ IsSubgradientAt g (-u') v := by
  have hfirst := subgradient_support_real hf hf'
  have hsecond := subgradient_support_real hg hg'
  have hfirst' := subgradient_support_real hf' hf
  have hsecond' := subgradient_support_real hg' hg
  have hdiff : (q' - q) + (v' - v) = 0 := by
    calc
      (q' - q) + (v' - v) = (q' + v') - (q + v) := by abel
      _ = 0 := by rw [hfeas, hfeas', sub_self]
  have hdot (p : Fin m → ℝ) : dotProduct p (q' - q) + dotProduct p (v' - v) = 0 := by
    rw [← dotProduct_add, hdiff, dotProduct_zero]
  have hsum : (f q).toReal + (g v).toReal = (f q').toReal + (g v').toReal := by
    have hu := hdot (-u)
    have hu' := hdot (-u')
    simp only [dotProduct_sub] at hu hu' hfirst hsecond hfirst' hsecond'
    linarith
  have heqf : (f q).toReal = (f q').toReal + dotProduct (-u') (q - q') := by
    have hu' := hdot (-u')
    simp only [dotProduct_sub] at hu' hfirst' hsecond' ⊢
    linarith
  have heqg : (g v).toReal = (g v').toReal + dotProduct (-u') (v - v') := by
    have hu' := hdot (-u')
    simp only [dotProduct_sub] at hu' hfirst' hsecond' ⊢
    linarith
  have transfer {φ : (Fin m → ℝ) → EReal} {a a' p : Fin m → ℝ}
      (ha : ∃ c : ℝ, φ a = c) (ha' : IsSubgradientAt φ p a')
      (heq : (φ a).toReal = (φ a').toReal + dotProduct p (a - a')) :
      IsSubgradientAt φ p a := by
    obtain ⟨c, hc⟩ := ha
    have hval := subgradient_value_real ha'
    obtain ⟨c', hc', hs'⟩ := ha'
    refine ⟨c, hc, ?_⟩
    intro z
    have h := hs' z
    rw [hval, ← EReal.coe_add] at h
    rw [hc, ← EReal.coe_add]
    convert h using 1
    congr 1
    rw [hc, EReal.toReal_coe, dotProduct_sub] at heq
    simp only [dotProduct_sub]
    linarith
  obtain ⟨cf, hcf, _⟩ := hf
  obtain ⟨cg, hcg, _⟩ := hg
  exact ⟨transfer ⟨cf, hcf⟩ hf' heqf, transfer ⟨cg, hcg⟩ hg' heqg⟩

end ADMM.IsSubgradientAt

namespace ADMM.UnitCircle.Supply

open ADMM.ConvergenceProof (subgradient_support_real)

/-- The real graph height relative to the origin. If zero is a subgradient at the origin,
the subtracted value is the minimum of the objective. -/
@[expose] noncomputable def graphValue {m : ℕ} (f : (Fin m → ℝ) → EReal)
    (x : Fin m → ℝ) : ℝ := (f x).toReal - (f 0).toReal

/-- The KKT origin bounds every finite graph height between zero and its
origin monotonicity pairing. -/
theorem graphValue_bounds {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hzero : IsSubgradientAt f 0 0) {x g : Fin m → ℝ}
    (hx : IsSubgradientAt f g x) :
    0 ≤ graphValue f x ∧ graphValue f x ≤ dotProduct g x := by
  have h₀ := subgradient_support_real hzero hx
  have h₁ := subgradient_support_real hx hzero
  simp only [zero_dotProduct, add_zero, zero_sub, dotProduct_neg] at h₀ h₁
  constructor <;> dsimp only [graphValue] <;> linarith

/-- Finite subgradient graph values identify the real graph height with the
extended-real objective difference, without a continuity assumption. -/
theorem graphValue_coe_eq {m : ℕ} {f : (Fin m → ℝ) → EReal}
    (hzero : IsSubgradientAt f 0 0) {x g : Fin m → ℝ}
    (hx : IsSubgradientAt f g x) : (graphValue f x : EReal) = f x - f 0 := by
  rw [graphValue, EReal.coe_sub, ← ADMM.ConvergenceProof.subgradient_value_real hx,
    ← ADMM.ConvergenceProof.subgradient_value_real hzero]

/-- Two directed lag comparisons have the signed potential difference used
in the discounted multiplier inequality. -/
theorem directed_lag_lower {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x y g h : Fin m → ℝ} (hx : IsSubgradientAt f g x)
    (hy : IsSubgradientAt f h y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) * (graphValue f x - graphValue f y) ≤
      a * dotProduct g (x - y) + b * dotProduct h (y - x) := by
  have hxy := subgradient_support_real hx hy
  have hyx := subgradient_support_real hy hx
  have h₁ : graphValue f x - graphValue f y ≤ dotProduct g (x - y) := by
    dsimp only [graphValue]
    simp only [dotProduct_sub] at hxy ⊢
    linarith
  have h₂ : graphValue f y - graphValue f x ≤ dotProduct h (y - x) := by
    dsimp only [graphValue]
    simp only [dotProduct_sub] at hyx ⊢
    linarith
  have h₁' := mul_le_mul_of_nonneg_left h₁ ha
  have h₂' := mul_le_mul_of_nonneg_left h₂ hb
  nlinarith

end ADMM.UnitCircle.Supply
