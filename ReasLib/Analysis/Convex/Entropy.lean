/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Defs
import ReasLib.Analysis.Convex.StrongConvex.Hessian
import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.ProxRegularizer
public import ReasLib.Analysis.Convex.StrongConvex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Negative entropy on the standard simplex

The sum of the coordinate terms `xᵢ log xᵢ` is strongly convex on the standard simplex
with respect to the ℓ¹ norm. Adding the logarithm of the number of coordinates gives
a prox function that vanishes at the barycenter and attains its maximum at each vertex.
The module also gives strong convexity and prox diameter bounds in the coordinate supremum norm
and expands affine suprema penalized by normalized entropy.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapters 2 and 6.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators Gradient Topology

variable (n : ℕ)

/-- The entropy function `x ↦ ∑ᵢ xᵢ log xᵢ` on the canonical simplex ambient space
`Fin n → ℝ`. -/
@[expose] def entropyFunction : (Fin n → ℝ) → ℝ :=
  fun x ↦ ∑ i, x i * Real.log (x i)

/-- Evaluating `entropyFunction` expands to the coordinatewise entropy sum. -/
theorem entropyFunction_apply (x : Fin n → ℝ) :
    entropyFunction n x = ∑ i, x i * Real.log (x i) :=
  rfl

/-- The normalized entropy prox function on the standard simplex with `n` coordinates
adds `log n` to the coordinate entropy sum, for positive `n`. -/
@[expose] def normalizedEntropyProxFunction (n : ℕ+) : standardSimplex ℝ (Fin (n : ℕ)) → ℝ :=
  fun x ↦ Real.log (n : ℝ) + entropyFunction (n : ℕ) x

/-- At a point `x` of the standard simplex with `n` coordinates, the normalized entropy
prox function evaluates to `log n + ∑ᵢ xᵢ log xᵢ`. -/
theorem normalizedEntropyProxFunction_apply (n : ℕ+) (x : standardSimplex ℝ (Fin (n : ℕ))) :
    normalizedEntropyProxFunction n x =
      Real.log (n : ℝ) + ∑ i : Fin (n : ℕ), x i * Real.log (x i) := by
  rw [normalizedEntropyProxFunction, entropyFunction_apply]

/-- For affine scores `j ↦ ⟪a j, x⟫ + b j` weighted by points of the standard simplex,
the normalized entropy penalty with any real coefficient `μ` expands inside the supremum
into the coordinate entropy penalty and the constant shift `-μ * Real.log m`. -/
theorem sSup_normalizedEntropyAffine_eq_expansion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ+) (c x : E) (a : Fin (m : ℕ) → E) (b : Fin (m : ℕ) → ℝ) (μ : ℝ) :
    inner ℝ c x +
      sSup
        (Set.range fun u : standardSimplex ℝ (Fin (m : ℕ)) ↦
          (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
            μ * normalizedEntropyProxFunction m u) =
      inner ℝ c x +
        sSup
          (Set.range fun u : standardSimplex ℝ (Fin (m : ℕ)) ↦
            (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
              μ * ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
                μ * Real.log (m : ℝ)) := by
  refine congrArg (fun s : Set ℝ ↦ inner ℝ c x + sSup s) ?_
  ext y
  constructor <;> intro hy <;> rcases hy with ⟨u, rfl⟩ <;> refine ⟨u, ?_⟩
  · change
      (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
          μ * ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
            μ * Real.log (m : ℝ) =
        (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
          μ * normalizedEntropyProxFunction m u
    rw [normalizedEntropyProxFunction_apply]
    ring
  · change
      (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
          μ * normalizedEntropyProxFunction m u =
        (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
          μ * ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
            μ * Real.log (m : ℝ)
    rw [normalizedEntropyProxFunction_apply]
    ring

/-- At the barycenter of the standard simplex with positive dimension `n`,
the entropy sum is `-log n`. -/
theorem entropyFunction_barycenter_eq_neg_log (n : ℕ+) :
    entropyFunction (n : ℕ) (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ))) =
      -Real.log (n : ℝ) := by
  -- Expand the entropy sum, then rewrite every coordinate of the barycenter as `1 / n`.
  rw [entropyFunction_apply]
  have hbary (i : Fin (n : ℕ)) :
      (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ))) i = (n : ℝ)⁻¹ := by
    have hcoord :
        (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ))) i =
          (Fintype.card (Fin (n : ℕ)) : ℝ)⁻¹ :=
      standardSimplex.barycenter_apply i
    simpa [Fintype.card_fin] using hcoord
  simp_rw [hbary]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul]
  -- The constant sum reduces to `log ((n : ℝ)⁻¹)`, which is `- log n`.
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast n.pos
  calc
    (n : ℝ) * ((n : ℝ)⁻¹ * Real.log ((n : ℝ)⁻¹))
        = ((n : ℝ) * (n : ℝ)⁻¹) * Real.log ((n : ℝ)⁻¹) := by ring
    _ = Real.log ((n : ℝ)⁻¹) := by
          simp [hn_pos.ne']
    _ = -Real.log (n : ℝ) := by
          rw [Real.log_inv]

/-- The normalized entropy prox function vanishes at the barycenter of the
standard simplex, whose coordinates are all `1 / n`. -/
theorem normalizedEntropyProx_barycenter_eq_zero (n : ℕ+) :
    normalizedEntropyProxFunction n (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ))) = 0 := by
  -- Reduce the prox value to the already computed entropy value at the barycenter.
  rw [normalizedEntropyProxFunction, entropyFunction_barycenter_eq_neg_log]
  ring

/-- On the standard simplex with positive dimension `n`, the normalized entropy
prox function is bounded above by `log n`. -/
theorem normalizedEntropyProx_le_log (n : ℕ+) (x : standardSimplex ℝ (Fin (n : ℕ))) :
    normalizedEntropyProxFunction n x ≤ Real.log (n : ℝ) := by
  -- After expanding the prox-function, each coordinate contribution is nonpositive on `[0, 1]`.
  rw [normalizedEntropyProxFunction_apply]
  have hsum_nonpos : ∑ i : Fin (n : ℕ), x i * Real.log (x i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact Real.mul_log_nonpos (standardSimplex.zero_le x i) (standardSimplex.le_one x i)
  linarith

/-- The normalized entropy prox function equals `log n` at every vertex of the
standard simplex with positive dimension `n`. -/
theorem normalizedEntropyProx_vertex_eq_log (n : ℕ+) (i : Fin (n : ℕ)) :
    normalizedEntropyProxFunction n (standardSimplex.vertex i) = Real.log (n : ℝ) := by
  -- At a simplex vertex all entropy terms vanish: the `i`-coordinate is `1 * log 1`, and every
  -- other coordinate is `0 * log 0`.
  rw [normalizedEntropyProxFunction_apply]
  suffices hsum : ∑ j : Fin (n : ℕ), (standardSimplex.vertex i : standardSimplex ℝ (Fin (n : ℕ))) j *
      Real.log ((standardSimplex.vertex i : standardSimplex ℝ (Fin (n : ℕ))) j) = 0 by
    rw [hsum, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h : j = i
  · subst j
    simp [standardSimplex.vertex_coe]
  · simp [standardSimplex.vertex_coe, h]

/-- The greatest value in the range of the normalized entropy prox function on the
standard simplex is `log n`, attained at each vertex. -/
theorem normalizedEntropyProx_isGreatest_range (n : ℕ+) :
    IsGreatest (Set.range (normalizedEntropyProxFunction n)) (Real.log (n : ℝ)) := by
  have hzero_lt : 0 < (n : ℕ) := n.pos
  let i : Fin (n : ℕ) := ⟨0, hzero_lt⟩
  refine ⟨?_, ?_⟩
  · -- The maximum value is attained at a canonical simplex vertex.
    refine ⟨standardSimplex.vertex i, ?_⟩
    exact normalizedEntropyProx_vertex_eq_log n i
  · -- Every point in the range comes from a simplex point where the entropy correction is
    -- nonpositive, so the value cannot exceed `log n`.
    rintro y ⟨x, rfl⟩
    exact normalizedEntropyProx_le_log n x

/-- The supremum of the normalized entropy prox function on the standard simplex
with positive dimension `n` is `log n`. -/
theorem normalizedEntropyProx_sSup_range (n : ℕ+) :
    sSup (Set.range (normalizedEntropyProxFunction n)) = Real.log (n : ℝ) := by
  simpa using (normalizedEntropyProx_isGreatest_range n).csSup_eq

/-- The Euclidean-coordinate realization of the entropy function. -/
private def entropyCoordinateFunction : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ entropyFunction n ((EuclideanSpace.equiv (Fin n) ℝ) x)

/-- The diagonal continuous linear map that multiplies coordinate `i` by `(x i)⁻¹`. -/
private abbrev entropyCoordinateGradientFDeriv (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦
      (x i)⁻¹ • (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))

/-- The strict subprobability simplex
`{x : ℝⁿ | x_i > 0, ∑ i, x_i < 1}` in Euclidean coordinates. -/
private def openSubprobabilitySimplex : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

/-- The constant Euclidean vector with coordinates `(2 * (n + 1))⁻¹` in the strict
subprobability simplex. -/
private def subprobabilityInteriorAnchor : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ ((2 : ℝ) * (n + 1))⁻¹

/-- Membership in the Euclidean preimage of the standard simplex is
the coordinatewise nonnegativity-plus-sum-one condition. -/
private theorem mem_preimage_stdSimplex_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' standardSimplex ℝ (Fin n)) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  simp [standardSimplex]

/-- The strict subprobability simplex is open. -/
private theorem isOpen_openSubprobabilitySimplex :
    IsOpen (openSubprobabilitySimplex n) := by
  -- Each coordinate positivity constraint is open, and the strict sum bound is open as well.
  have hpos : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} := by
    simpa [ofPred_forall] using
      isOpen_iInter_of_finite fun i : Fin n ↦
        isOpen_lt continuous_const
          (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i)
  have hsum : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i < 1} := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, x i := by
      exact continuous_finsetSum _ fun i _ ↦
        PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i
    exact isOpen_lt hcont continuous_const
  simpa [openSubprobabilitySimplex, ofPred_and] using hpos.inter hsum

/-- The strict subprobability simplex is convex. -/
private theorem convex_openSubprobabilitySimplex :
    Convex ℝ (openSubprobabilitySimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro i
    -- Positivity is preserved because at least one endpoint weight is positive.
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0
      subst hb1
      simpa [openSubprobabilitySimplex] using hy.1 i
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hax_pos : 0 < a * x i := mul_pos ha_pos (hx.1 i)
      have hyb_nonneg : 0 ≤ b * y i := mul_nonneg hb (hy.1 i).le
      calc
        0 < a * x i + 0 := by linarith
        _ ≤ a * x i + b * y i := by linarith
        _ = (a • x + b • y) i := by simp [smul_eq_mul]
  · -- The sum constraint is affine, so the strict upper bound is preserved by convexity.
    have hxsum : ∑ i, x i < 1 := hx.2
    have hysum : ∑ i, y i < 1 := hy.2
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0
      subst hb1
      simpa [smul_eq_mul] using hy.2
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        subst hb0
        subst ha1
        simpa [smul_eq_mul] using hx.2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        calc
          ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
            simp [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
          _ < a * 1 + b * 1 := by
                have hax : a * ∑ i, x i < a := by nlinarith
                have hby : b * ∑ i, y i < b := by nlinarith
                linarith
          _ = 1 := by linarith

/-- The anchor point has strictly positive coordinates. -/
private theorem subprobabilityInteriorAnchor_pos (i : Fin n) :
    0 < subprobabilityInteriorAnchor n i := by
  -- The anchor is the constant vector with value `1 / (2 (n + 1))`.
  simp [subprobabilityInteriorAnchor]
  positivity

/-- The sum of the anchor coordinates is strictly less than one. -/
private theorem subprobabilityInteriorAnchor_sum_lt_one :
    ∑ i, subprobabilityInteriorAnchor n i < 1 := by
  -- The anchor sum is `n / (2 (n + 1))`, hence strictly smaller than `1`.
  have hsum :
      ∑ i, subprobabilityInteriorAnchor n i = (n : ℝ) / ((2 : ℝ) * (n + 1)) := by
    simp [subprobabilityInteriorAnchor, div_eq_mul_inv]
  rw [hsum]
  have hden : ((2 : ℝ) * (n + 1)) ≠ 0 := by positivity
  field_simp [hden]
  nlinarith

/-- The Euclidean Riesz functional is the sum of the coordinate
projections weighted by the coordinates of the representing vector. -/
private theorem toDual_eq_sum_pi_proj (v : EuclideanSpace ℝ (Fin n)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) v =
      ∑ i : Fin n,
        v i • (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  ext h
  -- Identify both linear forms by evaluating them on an arbitrary vector.
  change inner ℝ v h = _
  rw [PiLp.inner_apply]
  -- On Euclidean coordinates, both sides are the same finite sum `∑ i, hᵢ vᵢ`.
  change (∑ i : Fin n, h i * v i) = _
  simp [mul_comm]

/-- The Euclidean-coordinate entropy function is continuous. -/
private theorem entropyCoordinateFunction_continuous :
    Continuous (entropyCoordinateFunction n) := by
  -- Continuity follows termwise from the continuous extension of `x ↦ x log x`.
  -- Each coordinate term is continuous after composing with the corresponding projection.
  have hterms :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i * Real.log (x i) := by
    intro i hi
    exact Real.continuous_mul_log.comp
      (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i)
  -- Summing the coordinate terms recovers the entropy function.
  exact continuous_finsetSum _ hterms

/-- Every positive-time point on the segment from a standard simplex point to the
interior anchor lies in the strict subprobability simplex. -/
private theorem preimage_stdSimplex_segment_anchor_mem_openSubprobabilitySimplex
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' standardSimplex ℝ (Fin n)))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - t) • x + t • subprobabilityInteriorAnchor n ∈ openSubprobabilitySimplex n := by
  have hx' : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
    simpa using (mem_preimage_stdSimplex_iff (n := n) (x := x)).mp hx
  refine ⟨?_, ?_⟩
  · intro i
    -- The positive anchor makes every positive-time perturbation land in the strict interior.
    have hanchor : 0 < subprobabilityInteriorAnchor n i :=
      subprobabilityInteriorAnchor_pos (n := n) i
    have hright : 0 < t * subprobabilityInteriorAnchor n i := mul_pos ht.1 hanchor
    have hleft : 0 ≤ (1 - t) * x i := mul_nonneg (sub_nonneg.mpr ht.2) (hx'.1 i)
    calc
      0 < 0 + t * subprobabilityInteriorAnchor n i := by simpa using hright
      _ ≤ (1 - t) * x i + t * subprobabilityInteriorAnchor n i := by linarith
      _ = ((1 - t) • x + t • subprobabilityInteriorAnchor n) i := by
            simp [smul_eq_mul]
  · -- The sum interpolates between `1` and the anchor sum, so it becomes strict for `t > 0`.
    have hanchor : ∑ i, subprobabilityInteriorAnchor n i < 1 :=
      subprobabilityInteriorAnchor_sum_lt_one (n := n)
    calc
      ∑ i, ((1 - t) • x + t • subprobabilityInteriorAnchor n) i
          = (1 - t) * ∑ i, x i + t * ∑ i, subprobabilityInteriorAnchor n i := by
              simp [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
      _ < 1 := by
            nlinarith [hx'.2, hanchor, ht.1, ht.2]

/-- On the positive orthant, the Euclidean-coordinate entropy
gradient is the coordinate vector `log x + 1`. -/
private theorem entropyCoordinateFunction_hasGradientAt_of_pos
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 < x i) :
    HasGradientAt
      (entropyCoordinateFunction n)
      (WithLp.toLp 2 fun i ↦ Real.log (x i) + 1)
      x := by
  -- Work with the Fréchet derivative first, then identify it with the Riesz
  -- representative of the Euclidean gradient via `toDual_eq_sum_pi_proj`.
  have hsum :
      HasFDerivAt
        (entropyCoordinateFunction n)
        (∑ i : Fin n,
          (Real.log (x i) + 1) •
            (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        x := by
    have hterms :
        ∀ i ∈ (Finset.univ : Finset (Fin n)),
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin n) ↦ y i * Real.log (y i))
            (((Real.log (x i) + 1) : ℝ) •
              (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
            x := by
      intro i hi
      -- Differentiate the one-variable entropy term after the coordinate projection.
      have happly :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
            (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            x := by
        simpa using PiLp.hasFDerivAt_apply (2 : ENNReal) x i
      have hscalar :
          HasDerivAt
            (fun t : ℝ ↦ t * Real.log t)
            (Real.log (x i) + 1)
            (x i) := by
        exact Real.hasDerivAt_mul_log (hx i).ne'
      exact hscalar.comp_hasFDerivAt x happly
    -- Summing the coordinate derivatives gives the Fréchet derivative of the whole entropy sum.
    exact HasFDerivAt.fun_sum hterms
  have hfrechet :
      HasFDerivAt
        (entropyCoordinateFunction n)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 fun i ↦ Real.log (x i) + 1))
        x := by
    -- The summed coordinate functional is exactly the Riesz functional of `log x + 1`.
    simpa [toDual_eq_sum_pi_proj (n := n) (WithLp.toLp 2 fun i ↦ Real.log (x i) + 1)] using hsum
  -- Convert the Fréchet derivative into the Euclidean gradient witness.
  simpa using hfrechet.hasGradientAt

/-- The Euclidean-coordinate entropy function is `C²` on the strict
subprobability simplex. -/
private theorem entropy_contDiffOn_open_subprobability_simplex :
    ContDiffOn ℝ 2 (entropyCoordinateFunction n) (openSubprobabilitySimplex n) := by
  intro x hx
  have hterms :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiffWithinAt
          ℝ 2
          (fun y : EuclideanSpace ℝ (Fin n) ↦ y i * Real.log (y i))
          (openSubprobabilitySimplex n)
          x := by
    intro i hi
    -- Each coordinate projection is smooth, and positivity on the open simplex allows `log`.
    have happly :
        ContDiffWithinAt
          ℝ 2
          (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
          (openSubprobabilitySimplex n)
          x := by
      have hcont : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x := by
        exact (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt
      exact hcont.contDiffWithinAt
    have hlog :
        ContDiffWithinAt
          ℝ 2
          (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (y i))
          (openSubprobabilitySimplex n)
          x := by
      exact happly.log (hx.1 i).ne'
    exact happly.mul hlog
  -- Summing the coordinate `C²` terms gives `C²` regularity of the entropy sum.
  exact ContDiffWithinAt.sum hterms

/-- At a strict subprobability point, the derivative of the Euclidean entropy gradient
is the diagonal map with entries `(x i)⁻¹`. -/
private theorem EntropyGradient.hasFDerivAt
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openSubprobabilitySimplex n) :
    HasFDerivAt
      (gradient (entropyCoordinateFunction n))
      (entropyCoordinateGradientFDeriv (n := n) x)
      x := by
  -- Differentiate the explicit positive-orthant gradient field, then replace
  -- the totalized gradient by this field on a neighborhood of the positive point.
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 fun i ↦ Real.log (y i) + 1
  let H : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun y i ↦ Real.log (y i) + 1
  let H' : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i : Fin n ↦
      ((x i)⁻¹ : ℝ) •
        (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hEq : gradient (entropyCoordinateFunction n) =ᶠ[nhds x] G := by
    have hpos : {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < y i} ∈ nhds x := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < y i} := by
        simpa [ofPred_forall] using
          isOpen_iInter_of_finite fun i : Fin n ↦
            isOpen_lt continuous_const
              (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i)
      exact hopen.mem_nhds hx.1
    filter_upwards [hpos] with y hy
    exact (entropyCoordinateFunction_hasGradientAt_of_pos (n := n) hy).gradient
  have hH : HasFDerivAt H H' x := by
    rw [hasFDerivAt_pi]
    intro i
    have happly :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
          (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          x := by
      simpa using PiLp.hasFDerivAt_apply (2 : ENNReal) x i
    have hlog :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (y i))
          (((x i)⁻¹ : ℝ) •
            (PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
          x := by
      exact (Real.hasDerivAt_log (hx.1 i).ne').comp_hasFDerivAt x happly
    -- The added constant `1` does not change the derivative.
    simpa [H, H'] using hlog.add_const (1 : ℝ)
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
        (H x) := by
    simpa using PiLp.hasFDerivAt_toLp (2 : ENNReal) (H x)
  let T : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  have hG :
      HasFDerivAt
        G
        (T.comp H')
        x := by
    -- First differentiate the coordinate function `H`, then package the coordinates with `toLp`.
    exact hToLp.comp x hH
  -- Replace the abstract gradient by its explicit coordinate formula near the positive point.
  simpa [entropyCoordinateGradientFDeriv, H'] using hG.congr_of_eventuallyEq hEq

/-- On the strict subprobability simplex, the Euclidean entropy
Hessian acts diagonally with entries `x_i⁻¹`. -/
private theorem entropy_hessian_apply_on_open_subprobability_simplex
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openSubprobabilitySimplex n) (h : EuclideanSpace ℝ (Fin n)) :
    hessian (entropyCoordinateFunction n) x h = WithLp.toLp 2 fun i ↦ h i / x i := by
  have hderiv :=
    EntropyGradient.hasFDerivAt (n := n) hx
  -- The Hessian is the derivative of the gradient, now identified with the explicit diagonal map.
  rw [hessian_def, hderiv.fderiv]
  ext i
  simp [entropyCoordinateGradientFDeriv, div_eq_mul_inv, mul_comm]

/-- The Euclidean entropy Hessian quadratic form is
`∑ i, h_i^2 / x_i` on the strict subprobability simplex. -/
private theorem entropy_hessian_quadratic_form_on_open_subprobability_simplex
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openSubprobabilitySimplex n) (h : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (hessian (entropyCoordinateFunction n) x h) h =
      ∑ i, (h i) ^ (2 : ℕ) / x i := by
  -- Rewrite the Hessian by the explicit diagonal formula, then expand the Euclidean inner product.
  rw [entropy_hessian_apply_on_open_subprobability_simplex (n := n) hx h]
  simpa [pow_two, dotProduct, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 fun i ↦ h i / x i) h)

/-- The Euclidean entropy Hessian dominates the square of the
coordinate `ℓ₁` seminorm on the strict subprobability simplex. -/
private theorem entropy_hessian_lower_bound_l1_on_open_subprobability_simplex
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openSubprobabilitySimplex n) (h : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.l1Seminorm n h) ^ (2 : ℕ) ≤
      inner ℝ (hessian (entropyCoordinateFunction n) x h) h := by
  rw [entropy_hessian_quadratic_form_on_open_subprobability_simplex (n := n) hx h]
  rw [EuclideanSpace.l1Seminorm_apply]
  by_cases hn : n = 0
  · subst hn
    simp
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let s : ℝ := ∑ i : Fin n, x i
    let A : ℝ := ∑ i : Fin n, ‖h i‖
    let B : ℝ := ∑ i : Fin n, ‖h i‖ ^ (2 : ℕ) / x i
    have hs_pos : 0 < s := by
      dsimp [s]
      have hi0 : 0 < x i0 := hx.1 i0
      exact lt_of_lt_of_le hi0 <|
        Finset.single_le_sum (fun i hi => (hx.1 i).le) (Finset.mem_univ i0)
    have hs_le_one : s ≤ 1 := le_of_lt hx.2
    have hB_nonneg : 0 ≤ B := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hxi : 0 ≤ x i := (hx.1 i).le
      positivity
    have hTitu :
        A ^ (2 : ℕ) / s ≤ B := by
      dsimp [A, B, s]
      simpa [Real.norm_eq_abs, sq_abs] using
        (Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin n)) (fun i ↦ ‖h i‖)
          (fun i hi ↦ hx.1 i))
    have hmain : A ^ (2 : ℕ) ≤ s * B := by
      have hdiv := (div_le_iff₀ hs_pos).mp hTitu
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdiv
    have hsB : s * B ≤ B := by
      nlinarith
    simpa [A, B, Real.norm_eq_abs, sq_abs] using hmain.trans hsB

/-- In Euclidean coordinates, negative entropy is `1`-strongly convex on the preimage of the
standard simplex with respect to the coordinate `ℓ₁` seminorm. -/
theorem EuclideanSpace.entropyFunction_strongConvexOnWith_l1_preimage_stdSimplex :
    StrongConvexOnWith
      (EuclideanSpace.l1Seminorm n) 1
      ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' standardSimplex ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ entropyFunction n (EuclideanSpace.equiv (Fin n) ℝ x)) := by
  change StrongConvexOnWith (EuclideanSpace.l1Seminorm n) 1
    ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' standardSimplex ℝ (Fin n)) (entropyCoordinateFunction n)
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' standardSimplex ℝ (Fin n)
  have hS_conv : Convex ℝ S := by
    simpa [S] using
      (convex_standardSimplex ℝ (Fin n)).linear_preimage
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hopenStrong :
      StrongConvexOnWith
        (EuclideanSpace.l1Seminorm n) 1
        (openSubprobabilitySimplex n)
        (entropyCoordinateFunction n) := by
    rw [StrongConvexOnWith.iff_hessian_quadratic_form_lower_bound
      (p := EuclideanSpace.l1Seminorm n) (μ := (1 : ℝ))
      (U := openSubprobabilitySimplex n) (f := entropyCoordinateFunction n)]
    · intro x hx h
      simpa using entropy_hessian_lower_bound_l1_on_open_subprobability_simplex (n := n) hx h
    · norm_num
    · exact isOpen_openSubprobabilitySimplex (n := n)
    · exact convex_openSubprobabilitySimplex (n := n)
    · exact entropy_contDiffOn_open_subprobability_simplex (n := n)
  refine ⟨hS_conv, zero_lt_one, ?_⟩
  intro x hx y hy a b ha hb hab
  let z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  let xt : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (1 - t) • x + t • subprobabilityInteriorAnchor n
  let yt : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (1 - t) • y + t • subprobabilityInteriorAnchor n
  let zt : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (1 - t) • z + t • subprobabilityInteriorAnchor n
  have hIoc : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 := by
    have hlt_one : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt_one] with t ht0 ht1
    exact ⟨ht0, ht1.le⟩
  have hineq :
      ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        entropyCoordinateFunction n (zt t) ≤
          a * entropyCoordinateFunction n (xt t) +
            b * entropyCoordinateFunction n (yt t) -
              a * b * ((1 / 2 : ℝ) * ((1 - t) ^ (2 : ℕ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ))) := by
    filter_upwards [hIoc] with t ht
    have hxt : xt t ∈ openSubprobabilitySimplex n :=
      preimage_stdSimplex_segment_anchor_mem_openSubprobabilitySimplex (n := n) hx ht
    have hyt : yt t ∈ openSubprobabilitySimplex n :=
      preimage_stdSimplex_segment_anchor_mem_openSubprobabilitySimplex (n := n) hy ht
    have hstrong := hopenStrong.2.2 hxt hyt ha hb hab
    have hsegment : a • xt t + b • yt t = zt t := by
      ext i
      dsimp [xt, yt, zt, z]
      calc
        a * ((1 - t) * x i + t * subprobabilityInteriorAnchor n i) +
            b * ((1 - t) * y i + t * subprobabilityInteriorAnchor n i)
            = (1 - t) * (a * x i + b * y i) +
                (a + b) * (t * subprobabilityInteriorAnchor n i) := by ring
        _ = (1 - t) * (a * x i + b * y i) + t * subprobabilityInteriorAnchor n i := by
              rw [hab]
              ring
        _ = (1 - t) * (a * x i + b * y i) + t * subprobabilityInteriorAnchor n i := by rfl
    have hdiff :
        xt t - yt t = (1 - t) • (x - y) := by
      ext i
      dsimp [xt, yt]
      ring
    have hnorm :
        EuclideanSpace.l1Seminorm n (xt t - yt t) =
          (1 - t) * EuclideanSpace.l1Seminorm n (x - y) := by
      rw [hdiff, map_smul_eq_mul]
      simp [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hnorm_sq :
        (EuclideanSpace.l1Seminorm n (xt t - yt t)) ^ (2 : ℕ) =
          (1 - t) ^ (2 : ℕ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ) := by
      rw [hnorm]
      ring
    -- Rewrite the open-domain strong-convexity inequality in terms of the boundary-approximation
    -- path and the rescaled `ℓ₁` correction.
    have hstrong' := hstrong
    rw [hsegment, hnorm_sq] at hstrong'
    simpa [xt, yt, zt, z, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hstrong'
  have hxt_tendsto : Filter.Tendsto xt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
    have hcont : Continuous xt := by
      dsimp [xt]
      fun_prop
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 1
    simp [xt]
  have hyt_tendsto : Filter.Tendsto yt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y) := by
    have hcont : Continuous yt := by
      dsimp [yt]
      fun_prop
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 1
    simp [yt]
  have hzt_tendsto : Filter.Tendsto zt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds z) := by
    have hcont : Continuous zt := by
      dsimp [zt]
      fun_prop
    convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 1
    simp [zt]
  have hlhs :
      Filter.Tendsto
        (fun t : ℝ ↦ entropyCoordinateFunction n (zt t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (entropyCoordinateFunction n z)) := by
    exact (entropyCoordinateFunction_continuous (n := n)).tendsto z |>.comp hzt_tendsto
  have hrhs :
      Filter.Tendsto
        (fun t : ℝ ↦
          a * entropyCoordinateFunction n (xt t) +
            b * entropyCoordinateFunction n (yt t) -
              a * b * ((1 / 2 : ℝ) * ((1 - t) ^ (2 : ℕ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ))))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds
          (a * entropyCoordinateFunction n x +
            b * entropyCoordinateFunction n y -
              a * b * ((1 / 2 : ℝ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ)))) := by
    have hxtf :
        Filter.Tendsto
          (fun t : ℝ ↦ entropyCoordinateFunction n (xt t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (entropyCoordinateFunction n x)) := by
      exact (entropyCoordinateFunction_continuous (n := n)).tendsto x |>.comp hxt_tendsto
    have hytf :
        Filter.Tendsto
          (fun t : ℝ ↦ entropyCoordinateFunction n (yt t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (entropyCoordinateFunction n y)) := by
      exact (entropyCoordinateFunction_continuous (n := n)).tendsto y |>.comp hyt_tendsto
    have hcorr :
        Filter.Tendsto
          (fun t : ℝ ↦ a * b *
            ((1 / 2 : ℝ) * ((1 - t) ^ (2 : ℕ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ))))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (a * b * ((1 / 2 : ℝ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ)))) := by
      have hcont :
          Continuous fun t : ℝ ↦
            a * b *
              ((1 / 2 : ℝ) * ((1 - t) ^ (2 : ℕ) * (EuclideanSpace.l1Seminorm n (x - y)) ^ (2 : ℕ))) := by
        fun_prop
      convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 1
      simp
    exact (hxtf.const_mul a).add (hytf.const_mul b) |>.sub hcorr
  have hlimit := le_of_tendsto_of_tendsto hlhs hrhs hineq
  simpa [z, S, smul_eq_mul] using hlimit

/-- The negative entropy `x ↦ ∑ᵢ xᵢ log xᵢ` is `1`-strongly convex on the standard simplex
in `Fin n → ℝ` with respect to the coordinate `ℓ₁` seminorm. -/
theorem entropyFunction_strongConvexOnWith_l1_stdSimplex :
    StrongConvexOnWith (simplexL1Seminorm n) 1 (standardSimplex ℝ (Fin n)) (entropyFunction n) := by
  have hLp := strongConvexOnWith_normSeminorm_iff.mpr
    ⟨zero_lt_one, negative_entropy_on_stdSimplex_is_one_strongly_convex_l1 (n := n)⟩
  have h := hLp.comp_linearMap (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm.toLinearMap
  change StrongConvexOnWith (simplexL1Seminorm n) 1 (standardSimplex ℝ (Fin n))
    (fun x ↦ (negative_entropy_on_stdSimplex n x).toReal) at h
  refine ⟨h.1, h.2.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := h.1 hx hy ha hb hab
  have hineq := h.2.2 hx hy ha hb hab
  simpa only [entropyFunction_apply, negative_entropy_on_stdSimplex_toReal_of_mem hx,
    negative_entropy_on_stdSimplex_toReal_of_mem hy,
    negative_entropy_on_stdSimplex_toReal_of_mem hxy] using hineq

/-- The ambient normalized entropy formula `x ↦ log n + entropyFunction n x`
is `1`-strongly convex on the standard simplex with respect to its coordinate
`ℓ₁` seminorm. -/
theorem normalizedEntropyProx_strongConvexOn (n : ℕ+) :
    StrongConvexOnWith
      (simplexL1Seminorm (n : ℕ)) 1
      (standardSimplex ℝ (Fin (n : ℕ)))
      (fun x ↦ Real.log (n : ℝ) + entropyFunction (n : ℕ) x) :=
  (entropyFunction_strongConvexOnWith_l1_stdSimplex (n := (n : ℕ))).const_add
    (Real.log (n : ℝ))

/-- The normalized entropy formula in Euclidean coordinates is `1`-strongly
convex on the preimage of the standard simplex under the coordinate equivalence,
with respect to the Euclidean coordinate `ℓ₁` seminorm. -/
theorem EuclideanSpace.normalizedEntropyProx_strongConvexOn (n : ℕ+) :
    StrongConvexOnWith
      (EuclideanSpace.l1Seminorm (n : ℕ)) 1
      ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (n : ℕ)))
      (fun x : EuclideanSpace ℝ (Fin (n : ℕ)) ↦
        Real.log (n : ℝ) +
          entropyFunction (n : ℕ) ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) x)) :=
  (EuclideanSpace.entropyFunction_strongConvexOnWith_l1_preimage_stdSimplex
    (n := (n : ℕ))).const_add (Real.log (n : ℝ))

open scoped NNReal

/-- The squared `Pi`/sup norm on `Fin n → ℝ` is bounded by the sum of squared coordinates. -/
private lemma norm_sq_le_sum_sq_pi (n : ℕ) (z : Fin n → ℝ) :
    ‖z‖ ^ (2 : ℕ) ≤ ∑ i, (z i) ^ (2 : ℕ) := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp [Pi.norm_def]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    set f : Fin n → ℝ≥0 := fun i => ‖z i‖₊
    rcases Finset.exists_mem_eq_sup (s := Finset.univ) huniv f with ⟨i0, hi0, hsup⟩
    have hnorm : ‖z‖ = ‖z i0‖ := by
      simp [Pi.norm_def, f, hsup]
    have hle' : ‖z i0‖ ^ (2 : ℕ) ≤ ∑ i, ‖z i‖ ^ (2 : ℕ) := by
      have hle'' :
          ‖z i0‖ ^ (2 : ℕ) ≤
            ∑ i ∈ (Finset.univ : Finset (Fin n)), ‖z i‖ ^ (2 : ℕ) := by
        refine
          Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun i => ‖z i‖ ^ (2 : ℕ)) ?_ hi0
        intro i hi
        exact pow_two_nonneg ‖z i‖
      simpa using hle''
    calc
      ‖z‖ ^ (2 : ℕ) = ‖z i0‖ ^ (2 : ℕ) := by simp [hnorm]
      _ ≤ ∑ i, ‖z i‖ ^ (2 : ℕ) := hle'
      _ = ∑ i, (z i) ^ (2 : ℕ) := by
        simp [Real.norm_eq_abs]

/-- Derivative formula for `x ↦ x * log x - (1/2) * x^2` away from `0`. -/
private lemma deriv_mul_log_sub_half_sq {x : ℝ} (hx : x ≠ 0) :
    deriv (fun t : ℝ => t * Real.log t - (1 / 2 : ℝ) * t ^ 2) x = Real.log x + 1 - x := by
  have hdiff1 : DifferentiableAt ℝ (fun t : ℝ => t * Real.log t) x :=
    (Real.hasDerivAt_mul_log hx).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) x := by
    simp
  have hsub :=
    deriv_sub (f := fun t : ℝ => t * Real.log t) (g := fun t : ℝ => (1 / 2 : ℝ) * t ^ 2)
      (x := x) (hf := hdiff1) (hg := hdiff2)
  have hquad : deriv (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) x = x := by
    simp [pow_two]
    ring
  simpa [Real.deriv_mul_log hx, hquad] using! hsub

/-- Second derivative formula for `x ↦ x * log x - (1/2) * x^2` away from `0`. -/
private lemma deriv2_mul_log_sub_half_sq {x : ℝ} (hx : x ≠ 0) :
    deriv^[2] (fun t : ℝ => t * Real.log t - (1 / 2 : ℝ) * t ^ 2) x = x⁻¹ - 1 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  suffices
      ∀ᶠ y in nhds x,
        deriv (fun t : ℝ => t * Real.log t - (1 / 2 : ℝ) * t ^ 2) y = Real.log y + 1 - y by
    refine (Filter.EventuallyEq.deriv_eq this).trans ?_
    have hdiff : DifferentiableAt ℝ (fun y : ℝ => Real.log y + 1) x :=
      (Real.differentiableAt_log hx).add (differentiableAt_const _)
    have h :=
      deriv_sub (f := fun y : ℝ => Real.log y + 1) (g := fun y : ℝ => y) (x := x)
        (hf := hdiff) (hg := differentiableAt_id)
    simpa [sub_eq_add_neg, deriv_add_const, Real.deriv_log] using! h
  filter_upwards [eventually_ne_nhds hx] with y hy using deriv_mul_log_sub_half_sq (x := y) hy

/-- On `[0,1]`, `x ↦ x * log x` is `1`-strongly convex. -/
lemma Real.strongConvexOn_mul_log_Icc :
    StrongConvexOn (Set.Icc (0 : ℝ) 1) 1 (fun t : ℝ => t * Real.log t) := by
  -- use `StrongConvexOn`'s characterization on `ℝ` as convexity of `f(x) - (1/2) * ‖x‖^2`
  rw [strongConvexOn_iff_convex]
  -- rewrite `‖x‖^2` as `x^2` on `ℝ`
  have hconv :
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ => t * Real.log t - (1 / 2 : ℝ) * t ^ 2) := by
    refine
      convexOn_of_deriv2_nonneg (D := Set.Icc (0 : ℝ) 1) (f := fun t : ℝ =>
        t * Real.log t - (1 / 2 : ℝ) * t ^ 2) (hD := convex_Icc _ _) ?_ ?_ ?_ ?_
    · -- continuity on `[0,1]`
      have h1 : Continuous fun t : ℝ => t * Real.log t := Real.continuous_mul_log
      have h2 : Continuous fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 := by
        simpa using! (continuous_const.mul ((continuous_id).pow 2))
      exact (h1.sub h2).continuousOn
    · -- differentiability on the interior `(0,1)`
      have hsubset : Set.Ioo (0 : ℝ) 1 ⊆ ({0} : Set ℝ)ᶜ := by
        intro t ht
        simp [Set.mem_compl_iff, Set.mem_singleton_iff, ne_of_gt ht.1]
      have hmulLog :
          DifferentiableOn ℝ (fun t : ℝ => t * Real.log t) (Set.Ioo (0 : ℝ) 1) :=
        Real.differentiableOn_mul_log.mono hsubset
      have hquad' : Differentiable ℝ (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) := by
        simp
      have hquad :
          DifferentiableOn ℝ (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) (Set.Ioo (0 : ℝ) 1) :=
        hquad'.differentiableOn
      simpa [interior_Icc] using! hmulLog.sub hquad
    · -- differentiability of the derivative on the interior `(0,1)`
      have hsubset : Set.Ioo (0 : ℝ) 1 ⊆ ({0} : Set ℝ)ᶜ := by
        intro t ht
        simp [Set.mem_compl_iff, Set.mem_singleton_iff, ne_of_gt ht.1]
      have hderivEq :
          ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            deriv (fun u : ℝ => u * Real.log u - (1 / 2 : ℝ) * u ^ 2) t = Real.log t + 1 - t := by
        intro t ht
        exact deriv_mul_log_sub_half_sq (x := t) (ne_of_gt ht.1)
      have hExp :
          DifferentiableOn ℝ (fun t : ℝ => Real.log t + 1 - t) (Set.Ioo (0 : ℝ) 1) := by
        have hlog : DifferentiableOn ℝ Real.log (Set.Ioo (0 : ℝ) 1) :=
          Real.differentiableOn_log.mono hsubset
        have hconst : DifferentiableOn ℝ (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
          differentiableOn_const (c := (1 : ℝ))
        have : DifferentiableOn ℝ (fun t : ℝ => (Real.log t + 1) - t) (Set.Ioo (0 : ℝ) 1) :=
          (hlog.add hconst).sub differentiableOn_id
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hderiv :
          DifferentiableOn ℝ
            (deriv (fun u : ℝ => u * Real.log u - (1 / 2 : ℝ) * u ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
        hExp.congr (by intro t ht; exact hderivEq t ht)
      simpa [interior_Icc] using hderiv
    · -- second derivative nonnegativity on the interior `(0,1)`
      intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht
      have ht0 : t ≠ 0 := ne_of_gt ht'.1
      have ht1 : t ≤ 1 := le_of_lt ht'.2
      have htpos : 0 < t := ht'.1
      have hderiv2 := deriv2_mul_log_sub_half_sq (x := t) ht0
      -- `0 < t ≤ 1` implies `1 ≤ t⁻¹`, hence `0 ≤ t⁻¹ - 1`
      have hinv : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ htpos).2 ht1
      rw [hderiv2]
      exact sub_nonneg.mpr hinv
  -- convert back from `t^2` to `‖t‖^2`
  simpa [Real.norm_eq_abs, pow_two, abs_mul_self, sub_eq_add_neg, add_assoc, add_left_comm,
    add_comm, mul_assoc, mul_left_comm, mul_comm] using hconv

/-- The entropy sum is `1`-strongly convex on the real standard simplex for the supremum norm. -/
lemma entropyFunction_strongConvexOn_stdSimplex (n : ℕ) :
    StrongConvexOn (standardSimplex ℝ (Fin n)) 1 (entropyFunction n) := by
  classical
  unfold StrongConvexOn
  refine ⟨?_, ?_⟩
  · exact convex_standardSimplex ℝ (Fin n)
  · intro x hx y hy a b ha hb hab
    have hxIcc := mem_Icc_of_mem_standardSimplex hx
    have hyIcc := mem_Icc_of_mem_standardSimplex hy
    have hcoord :
        ∀ i : Fin n,
          ((a • x + b • y) i) * Real.log ((a • x + b • y) i) ≤
            a • (x i * Real.log (x i)) + b • (y i * Real.log (y i)) -
              a * b * ((1 : ℝ) / 2 * ‖x i - y i‖ ^ 2) := by
      intro i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (Real.strongConvexOn_mul_log_Icc).2 (hxIcc i) (hyIcc i) ha hb hab
    have hsum0 :
        (∑ i, ((a • x + b • y) i) * Real.log ((a • x + b • y) i)) ≤
          ∑ i,
            (a • (x i * Real.log (x i)) + b • (y i * Real.log (y i)) -
              a * b * ((1 : ℝ) / 2 * ‖x i - y i‖ ^ 2)) := by
      -- work directly with `Finset.univ.sum` to avoid simp-normalization of sums
      change
          (Finset.univ.sum fun i : Fin n =>
              ((a • x + b • y) i) * Real.log ((a • x + b • y) i)) ≤
            Finset.univ.sum fun i : Fin n =>
              (a • (x i * Real.log (x i)) + b • (y i * Real.log (y i)) -
                a * b * ((1 : ℝ) / 2 * ‖x i - y i‖ ^ (2 : ℕ)))
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hcoord i
    have hsum1 :
        (∑ i,
            (a • (x i * Real.log (x i)) + b • (y i * Real.log (y i)) -
              a * b * ((1 : ℝ) / 2 * ‖x i - y i‖ ^ (2 : ℕ)))) =
          a • (∑ i, x i * Real.log (x i)) + b • (∑ i, y i * Real.log (y i)) -
            a * b * (((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ)) := by
      simp [smul_eq_mul, sub_eq_add_neg, Finset.sum_add_distrib, Finset.mul_sum, add_comm, mul_assoc,
        mul_comm]
    have hnormSq : ‖x - y‖ ^ (2 : ℕ) ≤ ∑ i, ‖x i - y i‖ ^ (2 : ℕ) := by
      have h :=
        norm_sq_le_sum_sq_pi (n := n) (z := x - y)
      simpa [Pi.sub_apply, Real.norm_eq_abs, pow_two, abs_mul_self] using h
    have hab0 : 0 ≤ a * b := mul_nonneg ha hb
    have hhalf :
        ((1 : ℝ) / 2) * (‖x - y‖ ^ (2 : ℕ)) ≤ ((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hnormSq (by norm_num)
    have hpen :
        a * b * (((1 : ℝ) / 2) * (‖x - y‖ ^ (2 : ℕ))) ≤
          a * b * (((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hhalf hab0
    have hrelax :
        a • (∑ i, x i * Real.log (x i)) + b • (∑ i, y i * Real.log (y i)) -
            a * b * (((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ)) ≤
          a • (∑ i, x i * Real.log (x i)) + b • (∑ i, y i * Real.log (y i)) -
            a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ (2 : ℕ)) := by
      -- `‖x - y‖^2 ≤ ∑ ‖x_i - y_i‖^2` gives the relaxation under subtraction
      have hpen' :
          a * b * (((1 : ℝ) / 2) * (‖x - y‖ ^ (2 : ℕ))) ≤
            a * b * (((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ)) := hpen
      exact sub_le_sub_left hpen' _
    have hsum0'' :
        (∑ i, ((a • x + b • y) i) * Real.log ((a • x + b • y) i)) ≤
          a • (∑ i, x i * Real.log (x i)) + b • (∑ i, y i * Real.log (y i)) -
            a * b * (((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ)) := by
      calc
        (∑ i, ((a • x + b • y) i) * Real.log ((a • x + b • y) i)) ≤
            (∑ i,
                (a • (x i * Real.log (x i)) + b • (y i * Real.log (y i)) -
                  a * b * ((1 : ℝ) / 2 * ‖x i - y i‖ ^ (2 : ℕ)))) := hsum0
        _ =
            a • (∑ i, x i * Real.log (x i)) + b • (∑ i, y i * Real.log (y i)) -
              a * b * (((1 : ℝ) / 2) * ∑ i, ‖x i - y i‖ ^ (2 : ℕ)) := hsum1
    simpa only [entropyFunction_apply, one_div] using le_trans hsum0'' hrelax

/-- The entropy prox-function has prox-diameter bounded by `log n` on the standard simplex. -/
lemma normalizedEntropyProx_diameterBound_stdSimplex (n : ℕ) :
    IsProxDiameterBound (standardSimplex ℝ (Fin n))
      (fun x => Real.log (n : ℝ) + entropyFunction n x) (Real.log (n : ℝ)) := by
  classical
  intro x hx
  have hxIcc := mem_Icc_of_mem_standardSimplex hx
  have hsum_nonpos : (∑ i, x i * Real.log (x i)) ≤ 0 := by
    have h' :
        (Finset.univ.sum fun i : Fin n => x i * Real.log (x i)) ≤
          (Finset.univ.sum fun _ : Fin n => (0 : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hxi := hxIcc i
      exact Real.mul_log_nonpos hxi.1 hxi.2
    simpa using h'
  change Real.log (n : ℝ) + entropyFunction n x ≤ Real.log (n : ℝ)
  rw [entropyFunction_apply]
  linarith

/-- On two real standard simplices, entropy shifted by the logarithm of the dimension
is `1`-strongly convex for the supremum norm and bounded above by that logarithm. -/
theorem normalizedEntropyProx_pair_bounds (n m : ℕ) :
    let d1 : (Fin n → ℝ) → ℝ :=
      fun x => Real.log (n : ℝ) + entropyFunction n x
    let d2 : (Fin m → ℝ) → ℝ :=
      fun u => Real.log (m : ℝ) + entropyFunction m u
    StrongConvexOn (standardSimplex ℝ (Fin n)) 1 d1 ∧
      StrongConvexOn (standardSimplex ℝ (Fin m)) 1 d2 ∧
      IsProxDiameterBound (standardSimplex ℝ (Fin n)) d1 (Real.log (n : ℝ)) ∧
      IsProxDiameterBound (standardSimplex ℝ (Fin m)) d2 (Real.log (m : ℝ)) := by
  classical
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- strong convexity of `d1`
    simpa using
      (StrongConvexOn.const_add (c := Real.log (n : ℝ))
        (entropyFunction_strongConvexOn_stdSimplex (n := n)))
  · -- strong convexity of `d2`
    simpa using
      (StrongConvexOn.const_add (c := Real.log (m : ℝ))
        (entropyFunction_strongConvexOn_stdSimplex (n := m)))
  · -- prox-diameter bound for `d1`
    simpa using normalizedEntropyProx_diameterBound_stdSimplex (n := n)
  · -- prox-diameter bound for `d2`
    simpa using normalizedEntropyProx_diameterBound_stdSimplex (n := m)
