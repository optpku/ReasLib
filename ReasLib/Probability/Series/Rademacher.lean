/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Normed.Lp.FiniteSupport
public import ReasLib.Probability.Distributions.RealRademacher
public import ReasLib.Probability.Process.PartialSum
public import ReasLib.MeasureTheory.Function.LpConvergence
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rademacher series in `L²`

For independent symmetric Rademacher random variables, the `L²` norm of a finite
weighted sum equals the `ℓ²` norm of its coefficients. The finite-sum map extends
uniquely to a continuous linear isometry from square-summable real sequences into
`L²`. The weighted partial sums converge in `L²` to the image of the coefficient
sequence under this extension.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology lp

namespace ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The canonical L²(P) class of the n-th random variable in a family with symmetric
Rademacher marginals. -/
@[expose] def rademacherCoordinate
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P) (n : ℕ) :
    Lp ℝ 2 P :=
  (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).toLp (X n)

private def weightedCoordinate
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : lp.finitelySupportedL2) :
    ℕ → Lp ℝ 2 P :=
  fun n ↦ ((h : ℓ²(ℕ, ℝ)) n) • rademacherCoordinate P X hX_rademacher n

private theorem weightedCoordinate_hasFiniteSupport
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : lp.finitelySupportedL2) :
    Function.HasFiniteSupport (weightedCoordinate P X hX_rademacher h) := by
  exact h.2.subset <| by
    simpa [weightedCoordinate] using
      Function.support_smul_subset_left (h : ℓ²(ℕ, ℝ))
        (fun n ↦ rademacherCoordinate P X hX_rademacher n)

private theorem rademacherSeriesOnFiniteSupport_map_add
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h g : lp.finitelySupportedL2) :
    ∑ᶠ n, weightedCoordinate P X hX_rademacher (h + g) n =
      ∑ᶠ n, weightedCoordinate P X hX_rademacher h n +
        ∑ᶠ n, weightedCoordinate P X hX_rademacher g n := by
  -- Proof comment: all three `finsum`s are supported inside the union of the supports of `h`
  -- and `g`, so we can rewrite them over one common `Finset` and compare summands pointwise.
  let s : Finset ℕ := (h.2.union g.2).toFinset
  have hs_add :
      Function.support (weightedCoordinate P X hX_rademacher (h + g)) ⊆ s := by
    intro n hn
    have hsub :
        Function.support (((h + g : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ))) ⊆
          Function.support (h : ℓ²(ℕ, ℝ)) ∪ Function.support (g : ℓ²(ℕ, ℝ)) := by
      rw [Submodule.coe_add]
      exact Function.support_add (h : ℓ²(ℕ, ℝ)) (g : ℓ²(ℕ, ℝ))
    exact ((h.2.union g.2).mem_toFinset).2 <|
      hsub <| by
        simpa [weightedCoordinate] using
          (Function.support_smul_subset_left (((h + g : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)))
            (fun n ↦ rademacherCoordinate P X hX_rademacher n) hn)
  have hs_h :
      Function.support (weightedCoordinate P X hX_rademacher h) ⊆ s := by
    intro n hn
    have hsub :
        Function.support (weightedCoordinate P X hX_rademacher h) ⊆ Function.support
          (h : ℓ²(ℕ, ℝ)) := by
      simpa [weightedCoordinate] using
        (Function.support_smul_subset_left (h : ℓ²(ℕ, ℝ))
          (fun n ↦ rademacherCoordinate P X hX_rademacher n))
    exact ((h.2.union g.2).mem_toFinset).2 <| Set.mem_union_left _ <| hsub hn
  have hs_g :
      Function.support (weightedCoordinate P X hX_rademacher g) ⊆ s := by
    intro n hn
    have hsub :
        Function.support (weightedCoordinate P X hX_rademacher g) ⊆ Function.support
          (g : ℓ²(ℕ, ℝ)) := by
      simpa [weightedCoordinate] using
        (Function.support_smul_subset_left (g : ℓ²(ℕ, ℝ))
          (fun n ↦ rademacherCoordinate P X hX_rademacher n))
    exact ((h.2.union g.2).mem_toFinset).2 <| Set.mem_union_right _ <| hsub hn
  have hsum_add :
      ∑ᶠ n, weightedCoordinate P X hX_rademacher (h + g) n =
        ∑ n ∈ s, weightedCoordinate P X hX_rademacher (h + g) n :=
    finsum_eq_sum_of_support_subset _ hs_add
  have hsum_h :
      ∑ᶠ n, weightedCoordinate P X hX_rademacher h n =
        ∑ n ∈ s, weightedCoordinate P X hX_rademacher h n :=
    finsum_eq_sum_of_support_subset _ hs_h
  have hsum_g :
      ∑ᶠ n, weightedCoordinate P X hX_rademacher g n =
        ∑ n ∈ s, weightedCoordinate P X hX_rademacher g n :=
    finsum_eq_sum_of_support_subset _ hs_g
  rw [hsum_add, hsum_h, hsum_g]
  -- Proof comment: on the common support set, linearity is just the pointwise identity
  -- `(h n + g n) • eₙ = h n • eₙ + g n • eₙ`.
  calc
    ∑ n ∈ s, weightedCoordinate P X hX_rademacher (h + g) n
      = ∑ n ∈ s,
          (weightedCoordinate P X hX_rademacher h n +
            weightedCoordinate P X hX_rademacher g n) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            simpa [weightedCoordinate] using
              add_smul ((h : ℓ²(ℕ, ℝ)) n) ((g : ℓ²(ℕ, ℝ)) n)
                (rademacherCoordinate P X hX_rademacher n)
    _ = ∑ n ∈ s, weightedCoordinate P X hX_rademacher h n +
          ∑ n ∈ s, weightedCoordinate P X hX_rademacher g n := by
            rw [Finset.sum_add_distrib]

private theorem rademacherSeriesOnFiniteSupport_map_smul
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (c : ℝ) (h : lp.finitelySupportedL2) :
    ∑ᶠ n, weightedCoordinate P X hX_rademacher (c • h) n =
      c • ∑ᶠ n, weightedCoordinate P X hX_rademacher h n := by
  -- Proof comment: rewrite both sides over the original support of `h`; pointwise this is just
  -- the scalar identity `((c * h n) • eₙ) = c • (h n • eₙ)`.
  let s : Finset ℕ := h.2.toFinset
  have hs_smul :
      Function.support (weightedCoordinate P X hX_rademacher (c • h)) ⊆ s := by
    intro n hn
    have hsub :
        Function.support (weightedCoordinate P X hX_rademacher (c • h)) ⊆ Function.support
          (((c • h : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ))) := by
      simpa [weightedCoordinate] using
        (Function.support_smul_subset_left (((c • h : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)))
          (fun n ↦ rademacherCoordinate P X hX_rademacher n))
    have hsub' :
        Function.support (((c • h : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ))) ⊆ Function.support
          (h : ℓ²(ℕ, ℝ)) := by
      exact Function.support_const_smul_subset c (h : ℓ²(ℕ, ℝ))
    exact h.2.mem_toFinset.2 <| hsub' (hsub hn)
  have hs_h :
      Function.support (weightedCoordinate P X hX_rademacher h) ⊆ s := by
    intro n hn
    have hsub :
        Function.support (weightedCoordinate P X hX_rademacher h) ⊆ Function.support
          (h : ℓ²(ℕ, ℝ)) := by
      simpa [weightedCoordinate] using
        (Function.support_smul_subset_left (h : ℓ²(ℕ, ℝ))
          (fun n ↦ rademacherCoordinate P X hX_rademacher n))
    exact h.2.mem_toFinset.2 <| hsub hn
  have hsum_smul :
      ∑ᶠ n, weightedCoordinate P X hX_rademacher (c • h) n =
        ∑ n ∈ s, weightedCoordinate P X hX_rademacher (c • h) n :=
    finsum_eq_sum_of_support_subset _ hs_smul
  have hsum_h :
      ∑ᶠ n, weightedCoordinate P X hX_rademacher h n =
        ∑ n ∈ s, weightedCoordinate P X hX_rademacher h n :=
    finsum_eq_sum_of_support_subset _ hs_h
  rw [hsum_smul, hsum_h]
  -- Proof comment: once both sides are finite sums on the same index set, scalar compatibility is
  -- pointwise associativity of scalar multiplication in `L²(P)`.
  calc
    ∑ n ∈ s, weightedCoordinate P X hX_rademacher (c • h) n
      = ∑ n ∈ s, c • weightedCoordinate P X hX_rademacher h n := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          simp [weightedCoordinate, smul_smul]
    _ = c • ∑ n ∈ s, weightedCoordinate P X hX_rademacher h n := by
          rw [Finset.smul_sum]

/-- For `h ∈ ℓ^f`, the finite random series `R(h) = ∑ hₙ Xₙ` viewed as an element of
`L²(P)`. -/
def rademacherSeriesOnFiniteSupport
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P) :
    lp.finitelySupportedL2 →ₗ[ℝ] Lp ℝ 2 P where
  toFun := fun h ↦ ∑ᶠ n, weightedCoordinate P X hX_rademacher h n
  map_add' := rademacherSeriesOnFiniteSupport_map_add P X hX_rademacher
  map_smul' := rademacherSeriesOnFiniteSupport_map_smul P X hX_rademacher

/-- On `ℓ^f`, the operator `R` is the finite sum of the coordinates against the Rademacher family
`X`, over any finite set containing the support of `h`. -/
theorem rademacherSeriesOnFiniteSupport_apply
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : lp.finitelySupportedL2) {s : Finset ℕ}
    (hs : Function.support (h : ℓ²(ℕ, ℝ)) ⊆ s) :
    rademacherSeriesOnFiniteSupport P X hX_rademacher h =
      Finset.sum s fun n ↦
        ((h : ℓ²(ℕ, ℝ)) n) • rademacherCoordinate P X hX_rademacher n := by
  -- Proof comment: the `finsum` defining `R(h)` is supported inside the support of `h`, so any
  -- finite superset of that support gives the same finite sum formula.
  have hs_weighted :
      Function.support (weightedCoordinate P X hX_rademacher h) ⊆ s := by
    intro n hn
    have hsub :
        Function.support (weightedCoordinate P X hX_rademacher h) ⊆ Function.support
          (h : ℓ²(ℕ, ℝ)) := by
      simpa [weightedCoordinate] using
        (Function.support_smul_subset_left (h : ℓ²(ℕ, ℝ))
          (fun n ↦ rademacherCoordinate P X hX_rademacher n))
    exact hs (hsub hn)
  change ∑ᶠ n, weightedCoordinate P X hX_rademacher h n =
    Finset.sum s (fun n ↦ ((h : ℓ²(ℕ, ℝ)) n) • rademacherCoordinate P X hX_rademacher n)
  rw [finsum_eq_sum_of_support_subset _ hs_weighted]
  -- Proof comment: on the chosen finite support set, the summand is exactly the weighted
  -- coordinate by definition.
  refine Finset.sum_congr rfl ?_
  intro n hn
  simp [weightedCoordinate]

/-- Each Rademacher coordinate has mean `0` and variance `1`. -/
private theorem rademacherCoordinate_mean_zero_variance_one
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P) (n : ℕ) :
    P[X n] = 0 ∧ Var[X n; P] = 1 := by
  constructor
  · -- Proof comment: transfer the expectation from the coordinate law to the model
    -- Rademacher law, whose mean is already computed.
    calc
      P[X n] = ∫ x, x ∂rademacherRealMeasure := (hX_rademacher n).integral_eq
      _ = 0 := integral_id_rademacherRealMeasure
  · -- Proof comment: the same law transfer identifies the variance with the variance of the
    -- identity under the symmetric Rademacher law.
    calc
      Var[X n; P] = Var[(id : ℝ → ℝ); rademacherRealMeasure] :=
        (hX_rademacher n).variance_eq
      _ = 1 := variance_id_rademacherRealMeasure

/-- A finite weighted Rademacher sum is represented in `L²(P)` by the
corresponding finite sum of weighted coordinate classes. -/
private theorem finiteWeightedCoordinate_sum_eq_toLp
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (a : ℕ → ℝ) (s : Finset ℕ) :
    ∑ n ∈ s, a n • rademacherCoordinate P X hX_rademacher n =
      (memLp_finsetSum s fun n _ ↦
        (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul (a n)).toLp
        (fun ω ↦ ∑ n ∈ s, a n * X n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      -- Proof comment: the empty finite sum is the zero class in `L²(P)`.
      simp
  | @insert i s hi ih =>
      -- Proof comment: split off the first summand, rewrite both pieces as `toLp` classes, and
      -- reassemble them with `MemLp.toLp_add`.
      have hiMem :
          MemLp (fun ω ↦ a i * X i ω) 2 P := by
        exact
          (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher i)).const_smul (a i)
      have hsMem :
          MemLp (fun ω ↦ ∑ n ∈ s, a n * X n ω) 2 P := by
        exact memLp_finsetSum s fun n hn ↦ by
          exact
            (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul (a n)
      have hhead :
          a i • rademacherCoordinate P X hX_rademacher i =
            hiMem.toLp (fun ω ↦ a i * X i ω) := by
        exact
          (MemLp.toLp_const_smul (a i)
            (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher i))).symm
      calc
        ∑ n ∈ insert i s, a n • rademacherCoordinate P X hX_rademacher n
            = a i • rademacherCoordinate P X hX_rademacher i +
                ∑ n ∈ s, a n • rademacherCoordinate P X hX_rademacher n := by
                  rw [Finset.sum_insert hi]
        _ = hiMem.toLp (fun ω ↦ a i * X i ω) +
              hsMem.toLp (fun ω ↦ ∑ n ∈ s, a n * X n ω) := by
                rw [hhead, ih]
        _ = (hiMem.add hsMem).toLp
              ((fun ω ↦ a i * X i ω) + fun ω ↦ ∑ n ∈ s, a n * X n ω) := by
                rw [← MemLp.toLp_add hiMem hsMem]
        _ =
            (memLp_finsetSum (insert i s) fun n _ ↦
              (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul
                (a n)).toLp
              (fun ω ↦ ∑ n ∈ insert i s, a n * X n ω) := by
                apply (MemLp.toLp_eq_toLp_iff _ _).2
                filter_upwards with ω
                rw [Finset.sum_insert hi]
                rfl

/-- The squared `L²` norm of a real `Lp` class is the second moment of
any representative. -/
private theorem toLpNormSq_eq_integral_sq {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = P[fun ω ↦ (f ω) ^ 2] := by
  -- Proof comment: identify the `L²` norm with the square root of the second moment, then square
  -- back using nonnegativity of the integral of `f²`.
  have hnorm : ‖hf.toLp f‖ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
    rw [Lp.norm_toLp]
    rw [show eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) by
      simpa [Real.sqrt_eq_rpow, one_div, sq_abs] using
        (MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf)]
    rw [ENNReal.toReal_ofReal]
    positivity
  calc
    ‖hf.toLp f‖ ^ 2 = (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) ^ 2 := by rw [hnorm]
    _ = P[fun ω ↦ (f ω) ^ 2] := by
          rw [Real.sq_sqrt]
          positivity

/-- The variance of a finite weighted Rademacher sum is the sum of the
squared coefficients. -/
private theorem finiteWeightedRademacherSum_variance_eq_sum_sq
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (a : ℕ → ℝ) (s : Finset ℕ) :
    Var[(fun ω ↦ ∑ n ∈ s, a n * X n ω); P] = ∑ n ∈ s, (a n) ^ 2 := by
  -- Proof comment: apply the finite-sum variance additivity theorem to the independent weighted
  -- coordinates, then rewrite each diagonal variance using the Rademacher variance `1`.
  have hmem :
      ∀ n ∈ s, MemLp (fun ω ↦ a n * X n ω) 2 P := by
    intro n hn
    exact
      (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul (a n)
  have hpairwise :
      Set.Pairwise (↑s) fun i j ↦
        (fun ω ↦ a i * X i ω) ⟂ᵢ[P] (fun ω ↦ a j * X j ω) := by
    intro i hi j hj hij
    exact IndepFun.comp₀ (hX_indep.indepFun hij)
      (hX_rademacher i).aemeasurable
      (hX_rademacher j).aemeasurable
      (measurable_const.mul measurable_id).aemeasurable
      (measurable_const.mul measurable_id).aemeasurable
  calc
    Var[(fun ω ↦ ∑ n ∈ s, a n * X n ω); P]
        = Var[∑ n ∈ s, fun ω ↦ a n * X n ω; P] := by
            refine congrArg (fun f : Ω → ℝ ↦ Var[f; P]) ?_
            funext ω
            simp
    _ = ∑ n ∈ s, Var[(fun ω ↦ a n * X n ω); P] := by
          exact IndepFun.variance_sum hmem hpairwise
    _ = ∑ n ∈ s, (a n) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rcases rademacherCoordinate_mean_zero_variance_one P X hX_rademacher n with ⟨-, hvar⟩
          rw [show Var[(fun ω ↦ a n * X n ω); P] = (a n) ^ 2 * Var[X n; P] by
            exact variance_smul (a n) (X n) P]
          simp [hvar]

/-- Each finite weighted partial sum belongs to `L²(P)`. -/
private theorem weightedPartialSum_memLp_two
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (a : ℕ → ℝ) (N : ℕ) :
    MemLp (fun ω ↦ partialSum (fun n ω ↦ a n * X n ω) N ω) 2 P := by
  -- Proof comment: each weighted coordinate is in `L²(P)`, and finite sums preserve `L²`.
  simpa [partialSum] using
    (memLp_finsetSum (Finset.range N) fun n _ ↦ by
      exact
        (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul (a n))

/-- On the active truncation range, the truncation agrees with the
original `ℓ²` sequence. -/
private theorem truncateL2_apply_of_mem_range (h : ℓ²(ℕ, ℝ)) {N n : ℕ}
    (hn : n ∈ Finset.range N) :
    (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n) = h n := by
  -- Proof comment: inside `Finset.range N`, the projection formula specializes to the original
  -- coefficient.
  simp [lp.truncateL2_apply, Finset.mem_range.1 hn]

-- Proof sketch: for finitely supported `h`, the random variable `R(h)` is a finite sum of
-- independent centered `{-1,1}`-valued coordinates. The cross-terms vanish, and each diagonal term
-- contributes `h n ^ 2`, so `‖R(h)‖_{L²(P)}^2 = ∑ h n ^ 2 = ‖h‖_{ℓ²}^2`.
/-- For independent Rademacher coordinates, the operator `R : ℓ^f → L²(P)` is an isometry on finitely
supported sequences. -/
theorem isometry_rademacherSeriesOnFiniteSupport
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P) :
    Isometry (rademacherSeriesOnFiniteSupport P X hX_rademacher) := by
  refine AddMonoidHomClass.isometry_of_norm _ ?_
  intro h
  -- Proof comment: rewrite `R(h)` as the `toLp` class of the scalar finite sum over the support
  -- of `h`, compute its second moment as a variance, and compare with the domain `ℓ²` norm.
  let s : Finset ℕ := h.2.toFinset
  have hs :
      Function.support (h : ℓ²(ℕ, ℝ)) ⊆ s := by
    intro n hn
    exact h.2.mem_toFinset.2 hn
  have hrepr :
      rademacherSeriesOnFiniteSupport P X hX_rademacher h =
        ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) • rademacherCoordinate P X hX_rademacher n := by
    exact rademacherSeriesOnFiniteSupport_apply P X hX_rademacher h hs
  have hmem :
      MemLp (fun ω ↦ ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω) 2 P := by
    exact memLp_finsetSum s fun n hn ↦ by
      exact
        (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul
          (((h : ℓ²(ℕ, ℝ)) n))
  have htoLp :
      rademacherSeriesOnFiniteSupport P X hX_rademacher h =
        hmem.toLp (fun ω ↦ ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω) := by
    calc
      rademacherSeriesOnFiniteSupport P X hX_rademacher h
          = ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) • rademacherCoordinate P X hX_rademacher n := hrepr
      _ =
          (memLp_finsetSum s fun n _ ↦
            (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul
              (((h : ℓ²(ℕ, ℝ)) n))).toLp
            (fun ω ↦ ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω) := by
              simpa using
                finiteWeightedCoordinate_sum_eq_toLp P X hX_rademacher
                  (fun n ↦ ((h : ℓ²(ℕ, ℝ)) n)) s
  have hmean :
      P[fun ω ↦ ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω] = 0 := by
    -- Proof comment: each coordinate has mean zero, so the finite weighted sum is centered.
    have hInt :
        ∀ n ∈ s, Integrable (fun ω ↦ ((h : ℓ²(ℕ, ℝ)) n) * X n ω) P := by
      intro n hn
      exact
        ((memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul
          (((h : ℓ²(ℕ, ℝ)) n))).integrable (by norm_num)
    rw [integral_finsetSum s hInt]
    refine Finset.sum_eq_zero ?_
    intro n hn
    rcases rademacherCoordinate_mean_zero_variance_one P X hX_rademacher n with ⟨hmean_n, -⟩
    rw [integral_const_mul]
    simp [hmean_n]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  calc
    ‖rademacherSeriesOnFiniteSupport P X hX_rademacher h‖ ^ 2
        = ‖hmem.toLp (fun ω ↦ ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω)‖ ^ 2 := by
            rw [htoLp]
    _ = P[fun ω ↦ (∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω) ^ 2] := by
          exact toLpNormSq_eq_integral_sq hmem
    _ = Var[(fun ω ↦ ∑ n ∈ s, ((h : ℓ²(ℕ, ℝ)) n) * X n ω); P] := by
          symm
          exact ProbabilityTheory.variance_of_integral_eq_zero hmem.aemeasurable hmean
    _ = ∑ n ∈ s, (((h : ℓ²(ℕ, ℝ)) n) ^ 2) := by
          exact finiteWeightedRademacherSum_variance_eq_sum_sq P X hX_indep hX_rademacher
            (fun n ↦ ((h : ℓ²(ℕ, ℝ)) n)) s
    _ = ‖(h : ℓ²(ℕ, ℝ))‖ ^ 2 := by
          simpa [s] using (lp.finitelySupportedL2_norm_sq h).symm

private theorem rademacherSeriesOnFiniteSupport_norm_le
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P) :
    ∀ h : lp.finitelySupportedL2,
      ‖rademacherSeriesOnFiniteSupport P X hX_rademacher h‖ ≤
        1 * ‖lp.finitelySupportedL2.subtype h‖ := by
  intro h
  have hnorm :
      ‖rademacherSeriesOnFiniteSupport P X hX_rademacher h‖ = ‖h‖ :=
    ((rademacherSeriesOnFiniteSupport P X hX_rademacher).toLinearIsometry
      (isometry_rademacherSeriesOnFiniteSupport P X hX_indep hX_rademacher)).norm_map h
  simpa using hnorm.le

-- Proof sketch: `ℓ^f` is dense in `ℓ²(ℕ, ℝ)` by the canonical finite-support truncations, and the
-- isometry estimate above gives the norm bound needed for the standard dense-subspace extension
-- theorem.
/-- For independent Rademacher coordinates, the finite-support isometry `R : ℓ^f → L²(P)` has its canonical continuous
extension to all of `ℓ²(ℕ, ℝ)`. -/
@[expose] def rademacherSeries
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P) :
    ℓ²(ℕ, ℝ) →L[ℝ] Lp ℝ 2 P :=
  let _ := isometry_rademacherSeriesOnFiniteSupport P X hX_indep hX_rademacher
  (rademacherSeriesOnFiniteSupport P X hX_rademacher).extendOfNorm lp.finitelySupportedL2.subtype

/-- The canonical extension `rademacherSeries` agrees with the finite-sum operator `R` on
`ℓ^f`. -/
theorem rademacherSeries_eq_onFiniteSupport
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : lp.finitelySupportedL2) :
    rademacherSeries P X hX_indep hX_rademacher h =
      rademacherSeriesOnFiniteSupport P X hX_rademacher h := by
  simpa [rademacherSeries] using
    LinearMap.extendOfNorm_eq
      (by simpa using lp.denseRange_finitelySupportedL2)
      ⟨1, rademacherSeriesOnFiniteSupport_norm_le P X hX_indep hX_rademacher⟩
      h

/-- The canonical extension `rademacherSeries` is the unique continuous linear map on `ℓ²(ℕ, ℝ)`
whose restriction to `ℓ^f` is the finite-sum operator `R`. -/
theorem rademacherSeries_unique
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (R : ℓ²(ℕ, ℝ) →L[ℝ] Lp ℝ 2 P)
    (hR : R.toLinearMap.comp lp.finitelySupportedL2.subtype =
      rademacherSeriesOnFiniteSupport P X hX_rademacher) :
    rademacherSeries P X hX_indep hX_rademacher = R := by
  simpa [rademacherSeries] using
    (LinearMap.extendOfNorm_unique
      (by simpa using lp.denseRange_finitelySupportedL2)
      1
      (rademacherSeriesOnFiniteSupport_norm_le P X hX_indep hX_rademacher)
      R
      hR)

omit [MeasurableSpace Ω] in
/-- The truncation-weighted scalar sum agrees pointwise with the zero-based
partial sum. -/
private theorem truncationRangeScalarSum_eq_partialSum
    (X : ℕ → Ω → ℝ)
    (h : ℓ²(ℕ, ℝ)) (N : ℕ) :
    (fun ω ↦
      ∑ n ∈ Finset.range N,
        (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n) * X n ω) =
      fun ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω := by
  -- Proof comment: every active truncation coefficient agrees with `h n`, so the finite scalar
  -- sum is exactly the zero-based partial sum before passing to `L²(P)`.
  funext ω
  unfold partialSum
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [truncateL2_apply_of_mem_range h hn]

/-- The truncation scalar sum and the zero-based partial sum define the
same `L²(P)` class. -/
private theorem truncationRange_toLp_eq_partialSum_toLp
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : ℓ²(ℕ, ℝ)) (N : ℕ) :
    (memLp_finsetSum (Finset.range N) fun n _ ↦ by
      exact
        (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul
          ((((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n))).toLp
      (fun ω ↦
        ∑ n ∈ Finset.range N,
          (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n) * X n ω) =
      (weightedPartialSum_memLp_two P X hX_rademacher (fun n ↦ h n) N).toLp
        (fun ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω) := by
  -- Proof comment: both `toLp` representatives come from the same raw function, so it suffices
  -- to prove pointwise equality of the two finite sums.
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  filter_upwards with ω
  exact congrFun (truncationRangeScalarSum_eq_partialSum X h N) ω

/-- The image of the `N`-th truncation under the extended series map is
the `L²(P)` class of the corresponding weighted partial sum. -/
private theorem rademacherSeries_truncation_eq_partialSum_toLp
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : ℓ²(ℕ, ℝ)) (N : ℕ) :
    rademacherSeries P X hX_indep hX_rademacher
        (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ))) =
      (weightedPartialSum_memLp_two P X hX_rademacher (fun n ↦ h n) N).toLp
        (fun ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω) :=
by
  calc
    rademacherSeries P X hX_indep hX_rademacher
        (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)))
      = rademacherSeriesOnFiniteSupport P X hX_rademacher (lp.truncateL2 h N) := by
          simpa using
            rademacherSeries_eq_onFiniteSupport P X hX_indep hX_rademacher (lp.truncateL2 h N)
    _ = ∑ n ∈ Finset.range N,
          (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n) •
            rademacherCoordinate P X hX_rademacher n := by
          -- Proof comment: evaluate the finite-support operator on the canonical support set of
          -- the truncation.
          simpa using
            rademacherSeriesOnFiniteSupport_apply P X hX_rademacher (lp.truncateL2 h N)
              (lp.support_truncateL2_subset_range h N)
    _ =
        (memLp_finsetSum (Finset.range N) fun n _ ↦ by
          exact
            (memLp_two_of_hasLaw_rademacherRealMeasure P (hX_rademacher n)).const_smul
              ((((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n))).toLp
          (fun ω ↦
            ∑ n ∈ Finset.range N,
              (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n) * X n ω) := by
          -- Proof comment: apply the finite weighted-sum formula directly to the truncation
          -- coefficients before identifying the partial sum.
          exact
            (finiteWeightedCoordinate_sum_eq_toLp P X hX_rademacher
              (fun n ↦ (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ)) n))
              (Finset.range N))
    _ =
        (weightedPartialSum_memLp_two P X hX_rademacher (fun n ↦ h n) N).toLp
          (fun ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω) := by
            -- Proof comment: convert the raw truncation scalar sum to the zero-based partial sum
            -- by the dedicated pointwise equality.
            exact truncationRange_toLp_eq_partialSum_toLp P X hX_rademacher h N

/-- The extended series map sends the canonical truncations of `h` to a
convergent sequence in `L²(P)`. -/
private theorem rademacherSeries_truncation_tendsto
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : ℓ²(ℕ, ℝ)) :
    Tendsto
      (fun N ↦
        rademacherSeries P X hX_indep hX_rademacher
          (((lp.truncateL2 h N : lp.finitelySupportedL2) : ℓ²(ℕ, ℝ))))
      atTop
      (𝓝 (rademacherSeries P X hX_indep hX_rademacher h)) := by
  -- Proof comment: continuity of the extended linear map transports the convergence of the
  -- truncations in `ℓ²(ℕ, ℝ)`.
  exact
    ((rademacherSeries P X hX_indep hX_rademacher).continuous.tendsto _).comp
      (lp.tendsto_truncateL2 h)

-- Proof sketch: approximate `h ∈ ℓ²` by the canonical truncations in `ℓ^f`, apply the extension
-- property of `rademacherSeries`, and identify the truncation images with the zero-based partial sums
-- `∑_{n < N} h_n X_n`.
/-- For `h ∈ ℓ²(ℕ, ℝ)`, the weighted partial sums converge in `L²(P)` to the
extended random series `R(h)`. -/
theorem tendstoInLp_rademacherSeries
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (h : ℓ²(ℕ, ℝ)) :
    TendstoInLp 2 P
      (fun N ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω)
      (rademacherSeries P X hX_indep hX_rademacher h) := by
  refine
    ⟨fun N ↦ weightedPartialSum_memLp_two P X hX_rademacher (fun n ↦ h n) N,
      Lp.memLp (rademacherSeries P X hX_indep hX_rademacher h), ?_⟩
  have hpartial :
      Tendsto
        (fun N ↦
          (weightedPartialSum_memLp_two P X hX_rademacher (fun n ↦ h n) N).toLp
            (fun ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω))
        atTop
        (𝓝 (rademacherSeries P X hX_indep hX_rademacher h)) := by
    -- Proof comment: rewrite each truncation image as the corresponding weighted partial sum.
    exact
      (rademacherSeries_truncation_tendsto P X hX_indep hX_rademacher h).congr' <|
        Filter.Eventually.of_forall fun N ↦
          rademacherSeries_truncation_eq_partialSum_toLp P X hX_indep hX_rademacher h N
  simpa [Lp.toLp_coeFn] using hpartial

private theorem memℓp_two_of_summable_sq (h : ℕ → ℝ) (hh_sq : Summable fun n ↦ h n ^ 2) :
    Memℓp h 2 := by
  refine memℓp_gen ?_
  simpa [pow_two, Real.norm_eq_abs, sq_abs] using hh_sq

-- Proof sketch: package the coefficient sequence `h` as an element of `ℓ²(ℕ, ℝ)` and apply
-- `tendstoInLp_rademacherSeries`.
/-- If `X 0, X 1, …` are independent random variables with the
symmetric `{-1, 1}`-valued law on `ℝ` and `∑ (h n)^2 < ∞`, then the weighted partial sums
`S_N(ω) = ∑_{n < N} h n * X n ω` converge in `L²(P)` to a square-integrable random variable.
The limit is represented by the value of the canonical operator
`rademacherSeries : ℓ²(ℕ, ℝ) → L²(P)`. -/
theorem exists_l2_limit_rademacherSeries
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (h : ℕ → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_rademacher : ∀ n, HasLaw (X n) rademacherRealMeasure P)
    (hh_sq : Summable fun n ↦ h n ^ 2) :
    ∃ R : Ω → ℝ,
      TendstoInLp 2 P
        (fun N ω ↦ partialSum (fun n ω ↦ h n * X n ω) N ω)
        R := by
  let hL2 : ℓ²(ℕ, ℝ) := ⟨h, memℓp_two_of_summable_sq h hh_sq⟩
  refine ⟨rademacherSeries P X hX_indep hX_rademacher hL2, ?_⟩
  exact tendstoInLp_rademacherSeries P X hX_indep hX_rademacher hL2

end

end ProbabilityTheory
