/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Quadratic
public import ReasLib.Analysis.Convex.Conjugate.DomainInterior
public import ReasLib.Analysis.Convex.Conjugate.Concave.FenchelYoung
public import ReasLib.Optimization.Duality.FenchelAttainment
public import ReasLib.Analysis.Calculus.ERealDifferentiability.Coordinate
import ReasLib.Analysis.Convex.AffinePrecomp
import ReasLib.Analysis.Convex.Differentiability
import ReasLib.Analysis.Convex.InfimalConvolution
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
import ReasLib.Analysis.Convex.Conjugate.Affine
import ReasLib.LinearAlgebra.Matrix.DotProduct
import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Data.EReal.RealTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moreau envelopes and decomposition in real coordinates

The Moreau envelope is the infimal convolution with the quadratic
`w(z) = ‖z‖² / 2`. For a closed proper convex function and its Fenchel
conjugate, the two envelopes sum to this quadratic. Both envelopes are finite
and differentiable, and each defining infimum is attained at a unique point.

At a common input `z`, the two minimizers `x` and `xStar` sum to `z`, and
`xStar` is a subgradient of the original function at `x`. Each envelope's
gradient equals the minimizer of the other envelope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970).
-/

@[expose] public section

open scoped Matrix Topology

namespace ERealConvex

/-- The coordinate quadratic is the self-dot product divided by two. -/
theorem quadraticHalfInner_eq_div {n : ℕ} (x : Fin n → ℝ) :
    quadraticHalfInner n x = (((dotProduct x x) / 2 : ℝ) : EReal) := by
  rw [quadraticHalfInner_apply]
  congr 1
  ring

/-- The coordinate quadratic is proper convex on the whole space. -/
theorem properConvex_quadraticHalfInner {n : ℕ} :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (quadraticHalfInner n) := by
  refine ⟨convexFunction_quadraticHalfInner n, ?_, ?_⟩
  · refine ⟨((0 : Fin n → ℝ), (0 : ℝ)), Set.mem_univ (0 : Fin n → ℝ), ?_⟩
    change quadraticHalfInner n 0 ≤ (0 : EReal)
    simp [quadraticHalfInner_eq_div]
  · intro x _
    simp [quadraticHalfInner_eq_div]

/-- The quadratic kernel expands additively with the Euclidean cross
term. -/
lemma quadraticHalfInner_add {n : ℕ}
    (u v : Fin n → ℝ) :
    quadraticHalfInner n (u + v) =
      quadraticHalfInner n u + ((dotProduct u v : ℝ) : EReal) +
        quadraticHalfInner n v := by
  -- Expand the square `|u + v|²` and collect the mixed term `⟪u, v⟫`.
  simp only [quadraticHalfInner_eq_div]
  have hreal :
      dotProduct (u + v) (u + v) / 2 =
        dotProduct u u / 2 + dotProduct u v + dotProduct v v / 2 := by
    simp [dotProduct, Finset.sum_add_distrib, mul_add, add_mul]
    have hcross : (∑ x, v x * u x) = ∑ x, u x * v x := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    rw [hcross]
    ring_nf
  exact_mod_cast hreal

/-- The quadratic kernel is everywhere nonnegative. -/
lemma quadraticHalfInner_nonneg {n : ℕ}
    (u : Fin n → ℝ) :
    (0 : EReal) ≤ quadraticHalfInner n u := by
  -- The kernel is one-half of the nonnegative square norm.
  simpa [quadraticHalfInner_eq_div] using
    (show (0 : ℝ) ≤ dotProduct u u / 2 by
      have hself : 0 ≤ dotProduct u u := dotProduct_self_nonneg (v := u)
      linarith)

/-- The Moreau envelope `f □ w` obtained by infimal convolution with the quadratic kernel
`w(z) = |z|^2 / 2`. -/
noncomputable def coordinateMoreauEnvelope {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    (Fin n → ℝ) → EReal :=
  fun z ↦ ⨅ x, f x + quadraticHalfInner n (z - x)

/-- A vector `x` attains the infimum defining the quadratic Moreau envelope of `f` at `z`. -/
def AttainsCoordinateMoreauEnvelopeAt {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (z x : Fin n → ℝ) : Prop :=
  coordinateMoreauEnvelope (n := n) f z = f x + quadraticHalfInner n (z - x)

/-- The translated quadratic is finite everywhere, so its effective
domain is all of `ℝ^n`. -/
lemma effectiveDomain_translatedQuadraticHalfInner {n : ℕ}
    (z : Fin n → ℝ) :
    effectiveDomain (Set.univ : Set (Fin n → ℝ))
      (fun x ↦ quadraticHalfInner n (z - x)) = Set.univ := by
  -- The translated kernel is real-valued at every point, hence never equals `⊤`.
  ext x
  simp [effectiveDomain_eq, quadraticHalfInner_eq_div]

/-- Negating the translated coordinate quadratic gives a proper concave function. -/
theorem properConcave_negTranslatedQuadratic {n : ℕ} (z : Fin n → ℝ) :
    ProperConvexFunctionOn Set.univ (fun x ↦ -(-quadraticHalfInner n (z - x))) := by
  have hEven : ∀ x : Fin n → ℝ, quadraticHalfInner n (z - x) =
      quadraticHalfInner n (x - z) := by
    intro x
    rw [← neg_sub x z]
    simp only [quadraticHalfInner_eq_div, neg_dotProduct_neg]
  simpa only [neg_neg, hEven] using properConvexFunctionOn_translate z
    (f := quadraticHalfInner n) properConvex_quadraticHalfInner

/-- The quadratic difference `w z - w (z - x⋆)` is the affine term
`⟪z, x⋆⟫ - w x⋆` obtained after conjugating the translated quadratic. -/
private lemma quadraticDifference_eq_dotSub {n : ℕ}
    (z xStar : Fin n → ℝ) :
    ((dotProduct z xStar : ℝ) : EReal) - quadraticHalfInner n xStar =
      quadraticHalfInner n z - quadraticHalfInner n (z - xStar) := by
  -- Expand the translated square and compare the real quadratic coefficients.
  simp only [quadraticHalfInner_eq_div]
  have hsq :
      dotProduct (z - xStar) (z - xStar) =
        dotProduct z z - dotProduct z xStar - dotProduct xStar z + dotProduct xStar xStar := by
    simp [dotProduct, sub_eq_add_neg, Finset.sum_add_distrib, mul_add, add_mul]
    ring_nf
  have hreal :
      (dotProduct z xStar : ℝ) - (dotProduct xStar xStar) / 2 =
        (dotProduct z z) / 2 - (dotProduct (z - xStar) (z - xStar)) / 2 := by
    rw [hsq, dotProduct_comm xStar z]
    ring
  exact_mod_cast hreal

/-- The concave conjugate of the negative translated quadratic is a difference of quadratics. -/
theorem concaveConjugate_negTranslatedQuadratic {n : ℕ} (z p : Fin n → ℝ) :
    concaveConjugate (fun x ↦ -quadraticHalfInner n (z - x)) p =
      quadraticHalfInner n z - quadraticHalfInner n (z - p) := by
  have hEven : (fun x ↦ quadraticHalfInner n (z - x)) =
      (fun x ↦ quadraticHalfInner n (x - z)) := by
    funext x
    rw [← neg_sub x z]
    simp only [quadraticHalfInner_eq_div, neg_dotProduct_neg]
  rw [concaveConjugate_eq_neg_fenchelConjugate]
  simp only [neg_neg]
  rw [hEven, fenchelConjugate_translate, fenchelConjugate_quadraticHalfInner,
    ← quadraticDifference_eq_dotSub]
  simp only [quadraticHalfInner_eq_div, neg_dotProduct, dotProduct_neg,
    ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  ring


/-- The explicit formula for the concave conjugate of the negated
translated quadratic implies that its effective domain is all of `ℝ^n`. -/
lemma effectiveDomain_negConcaveConjugate_negTranslatedQuadratic
    {n : ℕ} (z : Fin n → ℝ) :
    effectiveDomain Set.univ
      (fun p ↦ -concaveConjugate (fun x ↦ -quadraticHalfInner n (z - x)) p) = Set.univ := by
  -- Rewrite the negated concave conjugate as a difference of two finite quadratic values.
  ext xStar
  have hKernelZ_ne_top : quadraticHalfInner n z ≠ (⊤ : EReal) := by
    simp [quadraticHalfInner_eq_div]
  have hKernelZ_ne_bot : quadraticHalfInner n z ≠ (⊥ : EReal) := by
    simp [quadraticHalfInner_eq_div]
  have hKernelSub_ne_top : quadraticHalfInner n (z - xStar) ≠ (⊤ : EReal) := by
    simp [quadraticHalfInner_eq_div]
  have hKernelSub_ne_bot : quadraticHalfInner n (z - xStar) ≠ (⊥ : EReal) := by
    simp [quadraticHalfInner_eq_div]
  have hNegKernelSub_ne_top : -quadraticHalfInner n (z - xStar) ≠ (⊤ : EReal) := by
    simpa using hKernelSub_ne_bot
  have hNegKernelSub_ne_bot : -quadraticHalfInner n (z - xStar) ≠ (⊥ : EReal) := by
    simpa using hKernelSub_ne_top
  have hvalue :
      -(concaveConjugate (fun x ↦ -quadraticHalfInner n (z - x)) xStar) =
        quadraticHalfInner n (z - xStar) - quadraticHalfInner n z := by
    rw [concaveConjugate_negTranslatedQuadratic (n := n) z xStar]
    calc
      -(quadraticHalfInner n z - quadraticHalfInner n (z - xStar)) =
          -(quadraticHalfInner n z + -quadraticHalfInner n (z - xStar)) := by
            rfl
      _ = -quadraticHalfInner n z - (-quadraticHalfInner n (z - xStar)) := by
            exact
              EReal.neg_add
                (x := quadraticHalfInner n z)
                (y := -quadraticHalfInner n (z - xStar))
                (Or.inl hKernelZ_ne_bot) (Or.inl hKernelZ_ne_top)
      _ = quadraticHalfInner n (z - xStar) - quadraticHalfInner n z := by
            simp [sub_eq_add_neg, add_comm]
  -- That difference is always real-valued, so every `xStar` belongs to the effective domain.
  constructor
  · intro _
    simp
  · intro _
    simp [effectiveDomain_eq]
    change -concaveConjugate (fun x ↦ -quadraticHalfInner n (z - x)) xStar < ⊤
    rw [hvalue]
    let t : ℝ :=
      (dotProduct (z - xStar) (z - xStar)) / 2 - (dotProduct z z) / 2
    have ht :
        ((t : ℝ) : EReal) =
          quadraticHalfInner n (z - xStar) - quadraticHalfInner n z := by
      simp [t, quadraticHalfInner_eq_div, EReal.coe_sub]
    exact lt_top_iff_ne_top.2 (by
      intro htop
      have hEq : ((t : ℝ) : EReal) = (⊤ : EReal) := by simpa [ht] using htop
      exact EReal.coe_ne_top t hEq)

/-- The Fenchel dual objective for the negated translated quadratic is
the displayed Moreau complement term. -/
lemma fenchelDualObjective_negTranslatedQuadratic {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (z xStar : Fin n → ℝ) :
    fenchelDualObjective (n := n) f
        (fun x ↦ -quadraticHalfInner n (z - x)) xStar =
      quadraticHalfInner n z -
        (fenchelConjugate f xStar + quadraticHalfInner n (z - xStar)) := by
  -- Substitute the explicit quadratic conjugate formula, then reassociate the `EReal` terms.
  rw [fenchelDualObjective, concaveConjugate_negTranslatedQuadratic,
    sub_eq_add_neg, sub_eq_add_neg]
  have hKernel_ne_top :
      quadraticHalfInner n (z - xStar) ≠ (⊤ : EReal) := by
    simp [quadraticHalfInner_eq_div]
  have hKernel_ne_bot :
      quadraticHalfInner n (z - xStar) ≠ (⊥ : EReal) := by
    simp [quadraticHalfInner_eq_div]
  have hneg :
      -(fenchelConjugate f xStar + quadraticHalfInner n (z - xStar)) =
        -fenchelConjugate f xStar - quadraticHalfInner n (z - xStar) := by
    exact
      EReal.neg_add (x := fenchelConjugate f xStar)
        (y := quadraticHalfInner n (z - xStar))
        (Or.inr hKernel_ne_top) (Or.inr hKernel_ne_bot)
  calc
    quadraticHalfInner n z + -quadraticHalfInner n (z - xStar) +
        -fenchelConjugate f xStar =
      quadraticHalfInner n z +
        (-fenchelConjugate f xStar - quadraticHalfInner n (z - xStar)) := by
          simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = quadraticHalfInner n z +
          -(fenchelConjugate f xStar + quadraticHalfInner n (z - xStar)) := by
          rw [hneg]
    _ = quadraticHalfInner n z -
          (fenchelConjugate f xStar + quadraticHalfInner n (z - xStar)) := by
          simp [sub_eq_add_neg]

/-- The negative translated quadratic meets Fenchel's closed dual qualification
with a closed proper convex objective. -/
theorem fenchelDualQualification_negTranslatedQuadratic {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    let g : (Fin n → ℝ) → EReal := fun x ↦ -quadraticHalfInner n (z - x)
    ERealFunction.ClosedConvexFunction f ∧ ClosedConcaveFunction g ∧
      (euclideanRelativeInterior_fin n
        (effectiveDomain Set.univ (fun p ↦ -concaveConjugate g p)) ∩
        euclideanRelativeInterior_fin n (effectiveDomain Set.univ (fenchelConjugate f))).Nonempty := by
  have hproper := properConcave_negTranslatedQuadratic z
  have hconv : ConvexFunction (fun x ↦ quadraticHalfInner n (z - x)) := by
    simpa only [neg_neg, ConvexFunction] using hproper.1
  have hclosed := (ERealFunction.closedProper_of_convex_finite hconv
    (fun x ↦ by simp [quadraticHalfInner_eq_div])).1
  obtain ⟨_, p, hp⟩ := relativeInterior_effectiveDomain_and_conjugate_nonempty f hf_proper
  refine ⟨hf_closed, by simpa [ClosedConcaveFunction] using hclosed, p, ?_, hp⟩
  rw [effectiveDomain_negConcaveConjugate_negTranslatedQuadratic]
  exact mem_euclideanRelativeInterior_fin_univ p

/-- The primal and dual Fenchel objectives and values for the negative translated
quadratic are given by the coordinate Moreau envelopes. -/
theorem fenchelObjectives_negTranslatedQuadratic {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    let g : (Fin n → ℝ) → EReal := fun x ↦ -quadraticHalfInner n (z - x)
    fenchelPrimalObjective f g = (fun x ↦ f x + quadraticHalfInner n (z - x)) ∧
      (⨅ x, fenchelPrimalObjective f g x) = coordinateMoreauEnvelope f z ∧
      (∀ p, fenchelDualObjective f g p =
        quadraticHalfInner n z - (fenchelConjugate f p + quadraticHalfInner n (z - p))) ∧
      (⨆ p, fenchelDualObjective f g p) =
        quadraticHalfInner n z - coordinateMoreauEnvelope (fenchelConjugate f) z := by
  let g : (Fin n → ℝ) → EReal := fun x ↦ -quadraticHalfInner n (z - x)
  have hPrimal : fenchelPrimalObjective f g = fun x ↦ f x + quadraticHalfInner n (z - x) := by
    classical
    funext x
    unfold fenchelPrimalObjective
    simp only [g, neg_neg, effectiveDomain_translatedQuadraticHalfInner, Set.inter_univ]
    split_ifs with hx
    · simp [sub_eq_add_neg]
    · rw [not_mem_effectiveDomain_univ_imp_eq_top hx]
      simp [quadraticHalfInner_eq_div]
  have hDual (p : Fin n → ℝ) : fenchelDualObjective f g p =
      quadraticHalfInner n z - (fenchelConjugate f p + quadraticHalfInner n (z - p)) :=
    fenchelDualObjective_negTranslatedQuadratic f z p
  refine ⟨hPrimal, by rw [hPrimal]; rfl, hDual, ?_⟩
  change (⨆ p, fenchelDualObjective f g p) = _
  simp_rw [hDual]
  rw [quadraticHalfInner_eq_div (x := z)]
  simp only [coordinateMoreauEnvelope, sub_eq_add_neg]
  rw [← EReal.real_add_iSup, ereal_iSup_neg_eq_neg_iInf]

/-- The quadratic completion identity isolates the nonnegative remainder
measuring the failure of `z = x + x⋆`. -/
private lemma quadratic_sum_eq_kernel_plus_remainder {n : ℕ}
    (z x xStar : Fin n → ℝ) :
    ((dotProduct x xStar : ℝ) : EReal) +
        quadraticHalfInner n (z - x) +
        quadraticHalfInner n (z - xStar) =
      quadraticHalfInner n z +
        quadraticHalfInner n (z - x - xStar) := by
  -- Expand both quadratic terms and simplify the remaining bilinear expression.
  simp only [quadraticHalfInner_eq_div]
  have hreal :
      dotProduct x xStar + dotProduct (z - x) (z - x) / 2 +
          dotProduct (z - xStar) (z - xStar) / 2 =
        dotProduct z z / 2 + dotProduct (z - x - xStar) (z - x - xStar) / 2 := by
    simp [dotProduct, sub_eq_add_neg, Finset.sum_add_distrib, mul_add, add_mul]
    have hcross : (∑ i, xStar i * x i) = ∑ i, x i * xStar i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    rw [hcross]
    ring_nf
  exact_mod_cast hreal

/-- The coordinate Moreau envelope is the infimal convolution with the coordinate quadratic. -/
theorem coordinateMoreauEnvelope_eq_infimalConvolution {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    coordinateMoreauEnvelope f = infimal_convolution f (quadraticHalfInner n) := rfl

/-- for the negated translated quadratic, the concave Fenchel-Young
equality is exactly the decomposition equation `z = x + x⋆`. -/
private lemma concaveFenchelYoung_negTranslatedQuadratic_iff_sum {n : ℕ}
    (z x xStar : Fin n → ℝ) :
    ConcaveFenchelYoungEqualityAt
      (fun y : Fin n → ℝ ↦ -quadraticHalfInner n (z - y)) x xStar ↔
      z = x + xStar := by
  rw [ConcaveFenchelYoungEqualityAt]
  rw [concaveConjugate_negTranslatedQuadratic (n := n) z xStar]
  constructor
  · intro hEq
    -- Move the translated quadratic terms to the right so the completion identity can be applied.
    have hEq' :
        ((dotProduct x xStar : ℝ) : EReal) + quadraticHalfInner n (z - x) +
            quadraticHalfInner n (z - xStar) =
          quadraticHalfInner n z := by
      have hEqReal :
          -((dotProduct (z - x) (z - x)) / 2 : ℝ) +
              ((dotProduct z z) / 2 - (dotProduct (z - xStar) (z - xStar)) / 2) =
            dotProduct x xStar := by
        have hEqE :
            (((-((dotProduct (z - x) (z - x)) / 2 : ℝ) +
                ((dotProduct z z) / 2 - (dotProduct (z - xStar) (z - xStar)) / 2) : ℝ) :
                EReal)) =
              ((dotProduct x xStar : ℝ) : EReal) := by
          simpa [quadraticHalfInner_eq_div, sub_eq_add_neg] using hEq
        exact EReal.coe_eq_coe_iff.mp hEqE
      have hEqReal' :
          dotProduct x xStar + dotProduct (z - x) (z - x) / 2 +
              dotProduct (z - xStar) (z - xStar) / 2 =
            dotProduct z z / 2 := by
        linarith
      simpa only [quadraticHalfInner_eq_div, EReal.coe_add] using
        congrArg (fun t : ℝ ↦ (t : EReal)) hEqReal'
    have hQuad :=
      quadratic_sum_eq_kernel_plus_remainder (n := n) z x xStar
    rw [hEq'] at hQuad
    have hZero : quadraticHalfInner n (z - x - xStar) = 0 := by
      have hQuadReal :
          (dotProduct z z) / 2 =
            (dotProduct z z) / 2 +
              (dotProduct (z - x - xStar) (z - x - xStar)) / 2 := by
        have hQuadE :
            ((((dotProduct z z) / 2 : ℝ) : EReal)) =
              (((dotProduct z z / 2 +
                  dotProduct (z - x - xStar) (z - x - xStar) / 2 : ℝ) : EReal)) := by
          simpa [quadraticHalfInner_eq_div] using hQuad
        exact EReal.coe_eq_coe_iff.mp hQuadE
      have hzeroReal :
          (dotProduct (z - x - xStar) (z - x - xStar)) / 2 = (0 : ℝ) := by
        linarith [hQuadReal]
      rw [quadraticHalfInner_eq_div, hzeroReal, EReal.coe_zero]
    -- Vanishing of the nonnegative quadratic remainder forces the decomposition equation.
    have hZeroReal : z - x - xStar = 0 := by
      have hrealE :
          ((((dotProduct (z - x - xStar) (z - x - xStar)) / 2 : ℝ) : EReal)) = (0 : EReal) := by
        simpa [quadraticHalfInner_eq_div] using hZero
      have hreal :
          (dotProduct (z - x - xStar) (z - x - xStar)) / 2 = (0 : ℝ) :=
        EReal.coe_eq_coe_iff.mp hrealE
      have hself : dotProduct (z - x - xStar) (z - x - xStar) = 0 := by
        linarith
      exact dotProduct_self_eq_zero.mp hself
    have hsum : z = x + xStar := by
      have := congrArg (fun t : Fin n → ℝ ↦ t + x + xStar) hZeroReal
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    exact hsum
  · intro hSum
    subst hSum
    -- After substituting `z = x + x⋆`, the translated quadratic terms collapse to `w x⋆` and `w x`.
    have hxsub : x + xStar - x = xStar := by
      ext i
      simp
    have hxs : x + xStar - xStar = x := by
      ext i
      simp
    rw [hxsub, hxs]
    have hQuad := quadraticHalfInner_add (n := n) x xStar
    rw [hQuad]
    have hreal :
        -((dotProduct xStar xStar) / 2 : ℝ) +
            ((dotProduct x x / 2 + dotProduct x xStar + dotProduct xStar xStar / 2) -
              dotProduct x x / 2) =
          dotProduct x xStar := by
      ring
    have hE :
        (((-((dotProduct xStar xStar) / 2 : ℝ) +
            ((dotProduct x x / 2 + dotProduct x xStar + dotProduct xStar xStar / 2) -
              dotProduct x x / 2) : ℝ) : EReal)) =
          ((dotProduct x xStar : ℝ) : EReal) := by
      exact_mod_cast hreal
    simpa [quadraticHalfInner_eq_div, sub_eq_add_neg] using hE

/-- Simultaneous primal and dual Moreau attainers force the textbook
graph decomposition `z = x + x⋆` together with `x⋆ ∈ ∂f(x)`. -/
lemma graphDecomposition_of_coordinateMoreauAttainers {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (z x xStar : Fin n → ℝ)
    (hMoreauIdentity :
      coordinateMoreauEnvelope (n := n) f z +
          coordinateMoreauEnvelope (n := n) (fenchelConjugate f) z =
        quadraticHalfInner n z)
    (hPrimalAttain : AttainsCoordinateMoreauEnvelopeAt (n := n) f z x)
    (hDualAttain :
      AttainsCoordinateMoreauEnvelopeAt (n := n) (fenchelConjugate f) z xStar) :
    z = x + xStar ∧
      dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x := by
  let w1 : ℝ := dotProduct (z - x) (z - x) / 2
  let w2 : ℝ := dotProduct (z - xStar) (z - xStar) / 2
  let wz : ℝ := dotProduct z z / 2
  let wRem : ℝ := dotProduct (z - x - xStar) (z - x - xStar) / 2
  -- First rewrite the simultaneous attainment equations into a single equality of finite values.
  have hValueEq :
      f x + fenchelConjugate f xStar +
          (quadraticHalfInner n (z - x) +
            quadraticHalfInner n (z - xStar)) =
        quadraticHalfInner n z := by
    calc
      f x + fenchelConjugate f xStar +
          (quadraticHalfInner n (z - x) +
            quadraticHalfInner n (z - xStar)) =
        (f x + quadraticHalfInner n (z - x)) +
          (fenchelConjugate f xStar + quadraticHalfInner n (z - xStar)) := by
            simp [add_assoc, add_left_comm, add_comm]
      _ =
          coordinateMoreauEnvelope (n := n) f z +
            coordinateMoreauEnvelope (n := n) (fenchelConjugate f) z := by
              rw [hPrimalAttain, hDualAttain]
      _ = quadraticHalfInner n z := hMoreauIdentity
  have hfx_ne_bot : f x ≠ (⊥ : EReal) :=
    hf_proper.2.2 x (by simp)
  have hfStar_proper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f) :=
    proper_fenchelConjugate_of_proper (n := n) (f := f) hf_proper
  have hfxStar_ne_bot : fenchelConjugate f xStar ≠ (⊥ : EReal) :=
    hfStar_proper.2.2 xStar (by simp)
  have hfx_ne_top : f x ≠ (⊤ : EReal) := by
    intro hTop
    have hLeftTop :
        f x + fenchelConjugate f xStar +
            (quadraticHalfInner n (z - x) +
              quadraticHalfInner n (z - xStar)) =
          (⊤ : EReal) := by
      calc
        f x + fenchelConjugate f xStar +
            (quadraticHalfInner n (z - x) +
              quadraticHalfInner n (z - xStar)) =
          (⊤ : EReal) + fenchelConjugate f xStar +
            (quadraticHalfInner n (z - x) +
              quadraticHalfInner n (z - xStar)) := by
                rw [hTop]
        _ = (⊤ : EReal) +
              (quadraticHalfInner n (z - x) +
                quadraticHalfInner n (z - xStar)) := by
              rw [EReal.top_add_of_ne_bot hfxStar_ne_bot]
        _ = (⊤ : EReal) := by
              have hsum_ne_bot :
                  quadraticHalfInner n (z - x) +
                      quadraticHalfInner n (z - xStar) ≠ (⊥ : EReal) := by
                simp [quadraticHalfInner_eq_div]
              rw [EReal.top_add_of_ne_bot hsum_ne_bot]
    have hTopEq : quadraticHalfInner n z = (⊤ : EReal) := by
      exact hValueEq.symm.trans hLeftTop
    simp [quadraticHalfInner_eq_div] at hTopEq
  have hfxStar_ne_top : fenchelConjugate f xStar ≠ (⊤ : EReal) := by
    intro hTop
    have hLeftTop :
        f x + fenchelConjugate f xStar +
            (quadraticHalfInner n (z - x) +
              quadraticHalfInner n (z - xStar)) =
          (⊤ : EReal) := by
      calc
        f x + fenchelConjugate f xStar +
            (quadraticHalfInner n (z - x) +
              quadraticHalfInner n (z - xStar)) =
          f x + (⊤ : EReal) +
            (quadraticHalfInner n (z - x) +
              quadraticHalfInner n (z - xStar)) := by
                rw [hTop]
        _ = (⊤ : EReal) +
              (quadraticHalfInner n (z - x) +
                quadraticHalfInner n (z - xStar)) := by
              rw [EReal.add_top_of_ne_bot hfx_ne_bot]
        _ = (⊤ : EReal) := by
              have hsum_ne_bot :
                  quadraticHalfInner n (z - x) +
                      quadraticHalfInner n (z - xStar) ≠ (⊥ : EReal) := by
                simp [quadraticHalfInner_eq_div]
              rw [EReal.top_add_of_ne_bot hsum_ne_bot]
    have hTopEq : quadraticHalfInner n z = (⊤ : EReal) := by
      exact hValueEq.symm.trans hLeftTop
    simp [quadraticHalfInner_eq_div] at hTopEq
  let fx := (f x).toReal
  let fxStar := (fenchelConjugate f xStar).toReal
  have hfx : f x = (fx : EReal) := (EReal.coe_toReal hfx_ne_top hfx_ne_bot).symm
  have hfxStar : fenchelConjugate f xStar = (fxStar : EReal) :=
    (EReal.coe_toReal hfxStar_ne_top hfxStar_ne_bot).symm
  -- Convert the Moreau equality and the quadratic completion identity to real equalities.
  have hValueEqReal :
      fx + fxStar + w1 + w2 = wz := by
    have hValueEqE :
        ((((fx + fxStar + w1 + w2 : ℝ) : EReal))) =
          (((wz : ℝ) : EReal)) := by
      simpa [hfx, hfxStar, quadraticHalfInner_eq_div, w1, w2, wz, add_assoc, add_left_comm, add_comm]
        using hValueEq
    exact EReal.coe_eq_coe_iff.mp hValueEqE
  have hQuadReal :
      dotProduct x xStar + w1 + w2 = wz + wRem := by
    have hQuad :=
      quadratic_sum_eq_kernel_plus_remainder (n := n) z x xStar
    have hQuadE :
        ((((dotProduct x xStar + w1 + w2 : ℝ) : EReal))) =
          (((wz + wRem : ℝ) : EReal)) := by
      simpa [quadraticHalfInner_eq_div, w1, w2, wz, wRem] using hQuad
    exact EReal.coe_eq_coe_iff.mp hQuadE
  have hFenchelLeE :
      (((dotProduct x xStar : ℝ) : EReal)) ≤ f x + fenchelConjugate f xStar :=
    (fenchelYoung_and_eq_iff_subgradient f hf_proper x xStar).1
  have hFenchelLe :
      dotProduct x xStar ≤ fx + fxStar := by
    have hFenchelLeE' :
        (((dotProduct x xStar : ℝ) : EReal)) ≤ (((fx + fxStar : ℝ) : EReal)) := by
      simpa [hfx, hfxStar] using hFenchelLeE
    exact EReal.coe_le_coe_iff.mp hFenchelLeE'
  have hRemNonneg : 0 ≤ wRem := by
    dsimp [wRem]
    have hself : 0 ≤ dotProduct (z - x - xStar) (z - x - xStar) := dotProduct_self_nonneg _
    linarith
  have hDotEqPlusRem : dotProduct x xStar = fx + fxStar + wRem := by
    linarith [hValueEqReal, hQuadReal]
  have hRemZero : wRem = 0 := by
    linarith [hFenchelLe, hRemNonneg, hDotEqPlusRem]
  have hFenchelEqReal : fx + fxStar = dotProduct x xStar := by
    linarith [hDotEqPlusRem, hRemZero]
  have hFenchelEq :
      f x + fenchelConjugate f xStar = ((dotProduct x xStar : ℝ) : EReal) := by
    rw [hfx, hfxStar]
    exact_mod_cast hFenchelEqReal
  -- The quadratic completion identity now becomes the concave Fenchel-Young equality for `-w(z-·)`.
  have hConcaveEq :
      ConcaveFenchelYoungEqualityAt
        (fun y : Fin n → ℝ ↦ -quadraticHalfInner n (z - y)) x xStar := by
    rw [ConcaveFenchelYoungEqualityAt]
    rw [concaveConjugate_negTranslatedQuadratic (n := n) z xStar]
    have hConcaveReal : -w1 + (wz - w2) = dotProduct x xStar := by
      linarith [hValueEqReal, hFenchelEqReal]
    have hConcaveE :
        (((-w1 + (wz - w2) : ℝ) : EReal)) = ((dotProduct x xStar : ℝ) : EReal) := by
      exact_mod_cast hConcaveReal
    simpa [quadraticHalfInner_eq_div, w1, w2, wz] using hConcaveE
  have hSum : z = x + xStar :=
    (concaveFenchelYoung_negTranslatedQuadratic_iff_sum
      (n := n) z x xStar).1 hConcaveEq
  exact ⟨hSum, (fenchelYoung_and_eq_iff_subgradient f hf_proper x xStar).2.mp hFenchelEq⟩

/-- The coordinate quadratic is supported at each point by that point. -/
lemma self_mem_subgradientInequalitySet_quadraticHalfInner {n : ℕ}
    (x : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) x ∈ subgradientInequalitySet (quadraticHalfInner n) x := by
  change SatisfiesSubgradientInequality (quadraticHalfInner n) x (dotProductEquiv ℝ (Fin n) x)
  intro y
  -- Expand `w y` at `x + (y - x)` and keep only the affine part supported by the nonnegative
  -- quadratic remainder.
  have hExpand :
      quadraticHalfInner n y =
        quadraticHalfInner n x +
          ((dotProduct x (y - x) : ℝ) : EReal) +
            quadraticHalfInner n (y - x) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (quadraticHalfInner_add (n := n) x (y - x))
  calc
    quadraticHalfInner n y =
      quadraticHalfInner n x +
        ((dotProduct x (y - x) : ℝ) : EReal) +
          quadraticHalfInner n (y - x) := hExpand
    _ ≥ quadraticHalfInner n x +
        ((dotProductEquiv ℝ (Fin n) x (y - x) : ℝ) : EReal) := by
          have hstep :
              quadraticHalfInner n x +
                  ((dotProduct x (y - x) : ℝ) : EReal) ≤
                quadraticHalfInner n x +
                  ((dotProduct x (y - x) : ℝ) : EReal) +
                    quadraticHalfInner n (y - x) :=
            le_add_of_nonneg_right
              (quadraticHalfInner_nonneg (n := n) (y - x))
          simpa [dotProductEquiv_apply_apply] using hstep

/-- The only coordinate subgradient of the quadratic is its argument. -/
lemma eq_of_mem_subgradientInequalitySet_quadraticHalfInner {n : ℕ}
    (x v : Fin n → ℝ)
    (hv : dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet (quadraticHalfInner n) x) :
    v = x := by
  change SatisfiesSubgradientInequality (quadraticHalfInner n) x (dotProductEquiv ℝ (Fin n) v) at hv
  have hvAtV :
      quadraticHalfInner n v ≥
        quadraticHalfInner n x +
          ((dotProduct v (v - x) : ℝ) : EReal) := hv v
  -- Rewriting the quadratic inequality at `z = v` forces the squared norm of `v - x` to vanish.
  have hreal :
      dotProduct v v / 2 ≥ dotProduct x x / 2 + dotProduct v (v - x) := by
    simp only [quadraticHalfInner_eq_div] at hvAtV
    exact_mod_cast hvAtV
  have hExpand :
      dotProduct v v / 2 =
        dotProduct x x / 2 + dotProduct x (v - x) +
          dotProduct (v - x) (v - x) / 2 := by
    have hcross : (∑ i, x i * v i) = ∑ i, v i * x i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    simp [dotProduct, sub_eq_add_neg, Finset.sum_add_distrib, mul_add, add_mul]
    rw [hcross]
    ring_nf
  have hInner :
      dotProduct v (v - x) =
        dotProduct x (v - x) + dotProduct (v - x) (v - x) := by
    have hcross : (∑ i, x i * v i) = ∑ i, v i * x i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    simp [dotProduct, sub_eq_add_neg, Finset.sum_add_distrib, mul_add, add_mul]
    rw [hcross]
    ring_nf
  have hsq_le_zero :
      dotProduct (v - x) (v - x) ≤ 0 := by
    rw [hExpand, hInner] at hreal
    nlinarith
  have hsq_zero :
      dotProduct (v - x) (v - x) = 0 := by
    linarith [dotProduct_self_nonneg (v := v - x), hsq_le_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hsq_zero)

/-- A supporting slope complementary to an attaining point supports the envelope. -/
lemma coordinateMoreauEnvelope_subgradient_of_attainer {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (z x xStar : Fin n → ℝ)
    (hPrimalAttain : AttainsCoordinateMoreauEnvelopeAt f z x)
    (hSum : z = x + xStar)
    (hSub : dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x) :
    SatisfiesSubgradientInequality (coordinateMoreauEnvelope (n := n) f) z (dotProductEquiv ℝ (Fin n) xStar) := by
  intro y
  have hzEq :
      coordinateMoreauEnvelope (n := n) f z =
        f x + quadraticHalfInner n xStar := by
    simpa [AttainsCoordinateMoreauEnvelopeAt, hSum] using hPrimalAttain
  rw [hzEq, coordinateMoreauEnvelope]
  refine le_iInf ?_
  intro u
  have hSubAtU :
      f x + ((dotProduct xStar (u - x) : ℝ) : EReal) ≤ f u := by
    change SatisfiesSubgradientInequality f x (dotProductEquiv ℝ (Fin n) xStar) at hSub
    simpa [SatisfiesSubgradientInequality, dotProductEquiv_apply_apply] using hSub u
  have hKernelAtYU :
      quadraticHalfInner n xStar +
          ((dotProduct xStar ((y - u) - xStar) : ℝ) : EReal) ≤
        quadraticHalfInner n (y - u) := by
    have hKernelSub :=
      self_mem_subgradientInequalitySet_quadraticHalfInner (n := n) xStar
    change SatisfiesSubgradientInequality (quadraticHalfInner n) xStar
      (dotProductEquiv ℝ (Fin n) xStar) at hKernelSub
    simpa [SatisfiesSubgradientInequality, dotProductEquiv_apply_apply] using hKernelSub (y - u)
  have hInner :
      ((dotProduct xStar (u - x) : ℝ) : EReal) +
          ((dotProduct xStar ((y - u) - xStar) : ℝ) : EReal) =
        ((dotProduct xStar (y - z) : ℝ) : EReal) := by
    have hInnerReal :
        dotProduct xStar (u - x) + dotProduct xStar ((y - u) - xStar) =
          dotProduct xStar (y - z) := by
      rw [hSum]
      simp [dotProduct, sub_eq_add_neg, Finset.sum_add_distrib, mul_add]
      ring_nf
    exact_mod_cast hInnerReal
  have hAdd := add_le_add hSubAtU hKernelAtYU
  calc
    f x + quadraticHalfInner n xStar +
        ((dotProductEquiv ℝ (Fin n) xStar (y - z) : ℝ) : EReal)
      =
        (f x + ((dotProduct xStar (u - x) : ℝ) : EReal)) +
          (quadraticHalfInner n xStar +
            ((dotProduct xStar ((y - u) - xStar) : ℝ) : EReal)) := by
            rw [dotProductEquiv_apply_apply, ← hInner]
            simp [add_assoc, add_left_comm]
    _ ≤ f u + quadraticHalfInner n (y - u) := by
          simpa [add_assoc, add_left_comm, add_comm] using hAdd

/-- The coordinate Moreau envelope of a proper convex function is convex. -/
theorem convexFunction_coordinateMoreauEnvelope {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f) :
    ConvexFunction (coordinateMoreauEnvelope f) := by
  let q : (Fin n → ℝ) → ℝ := fun x ↦ dotProduct x x / 2
  have hq : quadraticHalfInner n = Real.toEReal ∘ q := by
    funext x
    exact quadraticHalfInner_eq_div x
  have hqConv : ConvexOn ℝ Set.univ q := by
    have h := (convexFunctionOn_univ_iff_is_convex_function _).mp
      (convexFunction_quadraticHalfInner n)
    rw [hq] at h
    have h' := (is_convex_function_iff_convexOn_toReal
      (f := Real.toEReal ∘ q) (by simp [Function.comp_def])).mp h
    simpa [effective_domain, Function.comp_def] using h'
  rw [coordinateMoreauEnvelope_eq_infimalConvolution, hq]
  apply (convexFunctionOn_univ_iff_is_convex_function _).mpr
  exact infimal_convolution_is_convex f q
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hf.1) hqConv

/-- A slope supporting the objective at an attaining point with complementary center
identifies an attaining point of the coordinate Moreau envelope. -/
private theorem coordinateMoreauAttainer_of_mem_subgradient {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {z x p : Fin n → ℝ}
    (hz : z = x + p) (hp : dotProductEquiv ℝ (Fin n) p ∈ subgradientInequalitySet f x) :
    AttainsCoordinateMoreauEnvelopeAt f z x := by
  have hzp : z - x = p := by rw [hz, add_sub_cancel_left]
  unfold AttainsCoordinateMoreauEnvelopeAt coordinateMoreauEnvelope
  apply le_antisymm (iInf_le _ x)
  rw [hzp]
  apply le_iInf
  intro y
  have h₁ := (mem_subgradientInequalitySet.mp hp) y
  have h₂ := (mem_subgradientInequalitySet.mp
    (self_mem_subgradientInequalitySet_quadraticHalfInner p)) (z - y)
  have hsum : y - x + (z - y - p) = 0 := by rw [hz]; abel
  have hpair : dotProductEquiv ℝ (Fin n) p (y - x) +
      dotProductEquiv ℝ (Fin n) p (z - y - p) = 0 := by
    rw [← map_add, hsum, map_zero]
  calc
    f x + quadraticHalfInner n p =
        (f x + (dotProductEquiv ℝ (Fin n) p (y - x) : EReal)) +
        (quadraticHalfInner n p + (dotProductEquiv ℝ (Fin n) p (z - y - p) : EReal)) := by
      rw [add_add_add_comm, ← EReal.coe_add, hpair, EReal.coe_zero, add_zero]
    _ ≤ f y + quadraticHalfInner n (z - y) := add_le_add h₁ h₂

/-- Complementary points of the subdifferential graph attain both coordinate Moreau envelopes. -/
theorem coordinateMoreauAttainers_of_graphDecomposition {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z x xStar : Fin n → ℝ)
    (hz : z = x + xStar)
    (hx : dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x) :
    AttainsCoordinateMoreauEnvelopeAt f z x ∧
      AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar :=
  ⟨coordinateMoreauAttainer_of_mem_subgradient hz hx,
    coordinateMoreauAttainer_of_mem_subgradient ((add_comm x xStar) ▸ hz)
      ((mem_subgradient_iff_mem_conjugate_subgradient f hf_closed hf_proper x xStar).mp hx)⟩

/-- Fenchel duality for the translated quadratic gives the two envelope values and
attainment on the primal side. -/
private theorem coordinateMoreau_primal_attained {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    coordinateMoreauEnvelope f z =
        quadraticHalfInner n z - coordinateMoreauEnvelope (fenchelConjugate f) z ∧
      ∃ x, AttainsCoordinateMoreauEnvelopeAt f z x := by
  let g : (Fin n → ℝ) → EReal := fun x ↦ -quadraticHalfInner n (z - x)
  obtain ⟨_, hg, hri⟩ := fenchelDualQualification_negTranslatedQuadratic f hf_closed hf_proper z
  obtain ⟨hEq, x, hx⟩ := fenchel_duality_primal_attained_of_conjugate_ri f g hf_proper
    (properConcave_negTranslatedQuadratic z) hf_closed hg hri
  obtain ⟨hObj, hPrimal, _, hDual⟩ := fenchelObjectives_negTranslatedQuadratic f hf_proper z
  have hObj' : fenchelPrimalObjective f g = _ := hObj
  have hPrimal' : (⨅ y, fenchelPrimalObjective f g y) = _ := hPrimal
  refine ⟨hPrimal'.symm.trans (hEq.trans hDual), x, ?_⟩
  change coordinateMoreauEnvelope f z = _
  rw [hPrimal'] at hx
  rw [hObj'] at hx
  exact hx

private theorem coordinateMoreauEnvelope_ne_top {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    coordinateMoreauEnvelope f z ≠ ⊤ := by
  obtain ⟨x, r, hx⟩ := properConvexFunctionOn_exists_finite_point hf
  apply ne_of_lt
  exact (iInf_le (fun y ↦ f y + quadraticHalfInner n (z - y)) x).trans_lt
    (by rw [hx, quadraticHalfInner_eq_div, ← EReal.coe_add]; exact EReal.coe_lt_top _)

/-- Every supporting slope of the envelope at an attaining point is its complementary vector. -/
private theorem eq_of_coordinateMoreauEnvelope_subgradient {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {z x p v : Fin n → ℝ}
    (hx : AttainsCoordinateMoreauEnvelopeAt f z x) (hz : z = x + p)
    (hfx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (hv : dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet (coordinateMoreauEnvelope f) z) :
    v = p := by
  apply eq_of_mem_subgradientInequalitySet_quadraticHalfInner p v
  apply mem_subgradientInequalitySet.mpr
  intro y
  have hUpper : coordinateMoreauEnvelope f (x + y) ≤ f x + quadraticHalfInner n y := by
    rw [coordinateMoreauEnvelope]
    simpa only [add_sub_cancel_left] using
      (iInf_le (fun u ↦ f u + quadraticHalfInner n (x + y - u)) x)
  have hLower := (mem_subgradientInequalitySet.mp hv) (x + y)
  have hzp : z - x = p := by rw [hz, add_sub_cancel_left]
  have hshift : x + y - z = y - p := by rw [hz]; abel
  change coordinateMoreauEnvelope f z = _ at hx
  rw [hx, hzp, hshift, add_assoc] at hLower
  have h := hLower.trans hUpper
  have hcoe := EReal.coe_toReal hfx.1 hfx.2
  rw [← hcoe] at h
  apply (EReal.addLECancellable_coe (f x).toReal).add_le_add_iff_left.mp h

/-- A finite coordinate Moreau envelope is differentiable wherever its infimum is attained. -/
private theorem coordinateMoreauEnvelope_differentiable_of_attainer {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf : ProperConvexFunctionOn Set.univ f)
    (hfinite : ∀ z, coordinateMoreauEnvelope f z ≠ ⊤ ∧ coordinateMoreauEnvelope f z ≠ ⊥)
    {z x : Fin n → ℝ} (hx : AttainsCoordinateMoreauEnvelopeAt f z x)
    (hfx : f x ≠ ⊤ ∧ f x ≠ ⊥) :
    ERealFunction.CoordinateDifferentiableAt (coordinateMoreauEnvelope f) z := by
  let F := coordinateMoreauEnvelope f
  have hdom : finite_domain F = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (mem_finite_domain_iff (f := F) (x := y)).mpr (hfinite y)
  have hz : z ∈ interior (finite_domain F) := by
    rw [hdom, interior_univ]
    exact Set.mem_univ _
  have hsub : (subdifferential F z).Subsingleton := by
    have hmem : z ∈ effective_domain F := (interior_subset hz).1
    rw [← subgradientInequalitySet_eq_subdifferential hmem]
    have hcenter : z = x + (z - x) := by abel
    have hunique (g : Module.Dual ℝ (Fin n → ℝ)) (hg : g ∈ subgradientInequalitySet F z) :
        g = dotProductEquiv ℝ (Fin n) (z - x) := by
      let e := dotProductEquiv ℝ (Fin n)
      have hgv : e (e.symm g) ∈ subgradientInequalitySet F z := by
        rwa [e.apply_symm_apply]
      have hv := eq_of_coordinateMoreauEnvelope_subgradient hx hcenter hfx hgv
      exact (e.apply_symm_apply g).symm.trans (congrArg e hv)
    exact fun g hg g' hg' ↦ (hunique g hg).trans (hunique g' hg').symm
  have hstrong : (strongDualSubdifferential F z).Subsingleton := by
    rw [strongDualSubdifferential_eq_image_subdifferential]
    exact hsub.image _
  have hc : is_convex_function F :=
    (convexFunctionOn_univ_iff_is_convex_function F).mp (convexFunction_coordinateMoreauEnvelope f hf)
  obtain ⟨g, _, hg⟩ :=
    exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton F z hc hz hstrong
  exact ERealFunction.coordinateDifferentiableAt_iff_is_differentiable_at.mpr
    ⟨hz, (hasFDerivAt_toReal_of_directionalDerivativeEq_apply F z hc hz hg).differentiableAt⟩

/-- The coordinate Moreau envelopes of a closed proper convex function and its conjugate sum to
the coordinate quadratic. Both are finite, attain their infima uniquely, and are differentiable.
Their gradients give the complementary components of the subdifferential graph decomposition. -/
theorem coordinateMoreau_decomposition {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) (z : Fin n → ℝ) :
    let primal := coordinateMoreauEnvelope f z
    let dual := coordinateMoreauEnvelope (fenchelConjugate f) z
    primal + dual = quadraticHalfInner n z ∧
      (primal ≠ ⊤ ∧ primal ≠ ⊥) ∧
      (dual ≠ ⊤ ∧ dual ≠ ⊥) ∧
      (∃! x, AttainsCoordinateMoreauEnvelopeAt f z x) ∧
      (∃! xStar, AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar) ∧
      (∀ x xStar,
        (AttainsCoordinateMoreauEnvelopeAt f z x ∧
          AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar) ↔
          (z = x + xStar ∧ dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x)) ∧
      (∃ hDiffPrimal : ERealFunction.CoordinateDifferentiableAt (coordinateMoreauEnvelope f) z,
        ∃ hDiffDual : ERealFunction.CoordinateDifferentiableAt
            (coordinateMoreauEnvelope (fenchelConjugate f)) z,
          ∀ x xStar, AttainsCoordinateMoreauEnvelopeAt f z x ∧
              AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar →
            x = ERealFunction.coordinateGradientAt hDiffDual ∧
            xStar = ERealFunction.coordinateGradientAt hDiffPrimal) := by
  dsimp
  have hc := fenchelConjugate_closedConvex (n := n) (f := f)
  have hfStarClosed : ERealFunction.ClosedConvexFunction (fenchelConjugate f) := ⟨hc.2, hc.1⟩
  have hfStar := proper_fenchelConjugate_of_proper n hf_proper
  have hBiconj := fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed.2 hf_closed.1
    (fun y => hf_proper.2.2 y (Set.mem_univ y))
  have hP := coordinateMoreau_primal_attained f hf_closed hf_proper
  have hD := coordinateMoreau_primal_attained (fenchelConjugate f) hfStarClosed hfStar
  have hPrimalFinite (y : Fin n → ℝ) :
      coordinateMoreauEnvelope f y ≠ ⊤ ∧ coordinateMoreauEnvelope f y ≠ ⊥ := by
    refine ⟨coordinateMoreauEnvelope_ne_top hf_proper y, ?_⟩
    intro hbot
    have htop := coordinateMoreauEnvelope_ne_top hfStar y
    apply htop
    simpa [hBiconj, hbot, quadraticHalfInner_eq_div] using (hD y).1
  have hDualFinite (y : Fin n → ℝ) :
      coordinateMoreauEnvelope (fenchelConjugate f) y ≠ ⊤ ∧
        coordinateMoreauEnvelope (fenchelConjugate f) y ≠ ⊥ := by
    refine ⟨coordinateMoreauEnvelope_ne_top hfStar y, ?_⟩
    intro hbot
    apply (hPrimalFinite y).1
    simpa [hbot, quadraticHalfInner_eq_div] using (hP y).1
  have hIdentity : coordinateMoreauEnvelope f z +
      coordinateMoreauEnvelope (fenchelConjugate f) z = quadraticHalfInner n z := by
    have h := EReal.sub_self (hDualFinite z).1 (hDualFinite z).2
    rw [(hP z).1]
    simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, add_zero] using
      congrArg (quadraticHalfInner n z + ·) h
  have hIff (x xStar : Fin n → ℝ) :
      (AttainsCoordinateMoreauEnvelopeAt f z x ∧
        AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z xStar) ↔
      (z = x + xStar ∧ dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x) :=
    ⟨fun h ↦ graphDecomposition_of_coordinateMoreauAttainers f hf_proper z x xStar
        hIdentity h.1 h.2,
      fun h ↦ coordinateMoreauAttainers_of_graphDecomposition f hf_closed hf_proper z x xStar
        h.1 h.2⟩
  obtain ⟨x, hx⟩ := (hP z).2
  obtain ⟨xStar, hxStar⟩ := (hD z).2
  have hxUnique (y : Fin n → ℝ) (hy : AttainsCoordinateMoreauEnvelopeAt f z y) : y = x :=
    add_right_cancel (((hIff y xStar).mp ⟨hy, hxStar⟩).1.symm.trans
      ((hIff x xStar).mp ⟨hx, hxStar⟩).1)
  have hxStarUnique (y : Fin n → ℝ)
      (hy : AttainsCoordinateMoreauEnvelopeAt (fenchelConjugate f) z y) : y = xStar :=
    add_left_cancel (((hIff x y).mp ⟨hx, hy⟩).1.symm.trans
      ((hIff x xStar).mp ⟨hx, hxStar⟩).1)
  have hfx : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    refine ⟨fun ht ↦ (hPrimalFinite z).1 ?_, hf_proper.2.2 x (Set.mem_univ x)⟩
    simpa [AttainsCoordinateMoreauEnvelopeAt, ht, quadraticHalfInner_eq_div] using hx
  have hfxStar : fenchelConjugate f xStar ≠ ⊤ ∧ fenchelConjugate f xStar ≠ ⊥ := by
    refine ⟨fun ht ↦ (hDualFinite z).1 ?_, hfStar.2.2 xStar (Set.mem_univ xStar)⟩
    simpa [AttainsCoordinateMoreauEnvelopeAt, ht, quadraticHalfInner_eq_div] using hxStar
  let hPrimal := coordinateMoreauEnvelope_differentiable_of_attainer hf_proper hPrimalFinite hx hfx
  let hDual := coordinateMoreauEnvelope_differentiable_of_attainer hfStar hDualFinite hxStar hfxStar
  have hGraph := (hIff x xStar).mp ⟨hx, hxStar⟩
  have hSub := coordinateMoreauEnvelope_subgradient_of_attainer f z x xStar hx hGraph.1 hGraph.2
  have hSubStar := coordinateMoreauEnvelope_subgradient_of_attainer
    (fenchelConjugate f) z xStar x hxStar (by rw [hGraph.1, add_comm])
    ((mem_subgradient_iff_mem_conjugate_subgradient f hf_closed hf_proper x xStar).mp hGraph.2)
  refine ⟨hIdentity, hPrimalFinite z, hDualFinite z, ⟨x, hx, hxUnique⟩,
    ⟨xStar, hxStar, hxStarUnique⟩, hIff, hPrimal, hDual, ?_⟩
  rintro y yStar ⟨hy, hyStar⟩
  rw [hxUnique y hy, hxStarUnique yStar hyStar]
  exact ⟨ERealFunction.eq_coordinateGradient_of_mem_subgradientPreimage
      (convexFunction_coordinateMoreauEnvelope _ hfStar) hDual hSubStar,
    ERealFunction.eq_coordinateGradient_of_mem_subgradientPreimage
      (convexFunction_coordinateMoreauEnvelope _ hf_proper) hPrimal hSub⟩

end ERealConvex
