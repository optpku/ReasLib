/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Moments.Basic
public import ReasLib.Probability.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.MeasureTheory.Measure.MultiplicativeTests

/-!
# Uniqueness of Laplace transforms on the nonnegative orthant

Finite measures supported on the nonnegative orthant are determined by their
Laplace transforms at nonnegative parameters. The proof applies the coordinatewise
map `x ↦ exp (-x)` to work on a compact cube, where integer Laplace parameters
give monomial moments. These moments determine the image measure, and applying
`-log` coordinatewise recovers the original measure.

In one dimension the module gives the corresponding uniqueness criterion for
finite measures on the nonnegative reals. It also shows that their Laplace
integrals are positive for probability measures and multiply under additive
convolution.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 15, 16 and 24.
-/

open scoped Pointwise
open MeasureTheory ProbabilityTheory
open scoped BigOperators BoundedContinuousFunction Topology

noncomputable section

variable {d : ℕ}
variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The compact cube used to encode the nonnegative orthant by the
coordinate map `x ↦ exp (-x)`. -/
private abbrev OrthantCube (d : ℕ) := Fin d → Set.Icc (0 : ℝ) 1

/-- The coordinatewise compactification kernel takes values in
`[0, 1]`. -/
private lemma compactifyOrthant_mem (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Real.exp (-max (x i) 0) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _ |>.le, ?_⟩
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (le_max_right _ _)

/-- The compactification sends `x` to the cube point with coordinates
`exp (-max (x i) 0)`. -/
private def compactifyOrthant (x : EuclideanSpace ℝ (Fin d)) : OrthantCube d :=
  fun i ↦ ⟨Real.exp (-max (x i) 0), compactifyOrthant_mem x i⟩

/-- A natural exponent vector viewed as an element of `ℝ^d`. -/
private def natExponentVector (n : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (n i : ℝ))

/-- The `i`-th coordinate of `natExponentVector n` is `n i`. -/
private lemma natExponentVector_apply (n : Fin d → ℕ) (i : Fin d) :
    natExponentVector (d := d) n i = (n i : ℝ) := by
  simp [natExponentVector, PiLp.toLp_apply]

/-- The natural exponent vector is coordinatewise nonnegative. -/
private lemma natExponentVector_nonneg (n : Fin d → ℕ) (i : Fin d) :
    0 ≤ natExponentVector (d := d) n i := by
  rw [natExponentVector_apply]
  exact Nat.cast_nonneg (n i)

/-- Applying `-log` coordinatewise recovers the orthant variable from a
cube point. -/
private def recoverOrthant (y : OrthantCube d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ -Real.log (y i))

/-- The cube monomial with exponent vector `n`. -/
private def cubeMonomial (n : Fin d → ℕ) : BoundedContinuousFunction (OrthantCube d) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    { toFun := fun y ↦ ∏ i, ((y i : Set.Icc (0 : ℝ) 1) : ℝ) ^ (n i)
      continuous_toFun := by
        refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
        exact (continuous_apply i).subtype_val.pow (n i) }

/-- The compactification map is continuous, hence measurable. -/
private lemma continuous_compactifyOrthant : Continuous (compactifyOrthant (d := d)) := by
  refine continuous_pi fun i ↦ ?_
  refine Continuous.subtype_mk ?_ fun x ↦ compactifyOrthant_mem x i
  exact Real.continuous_exp.comp
    (((PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i).max continuous_const).neg)

/-- The recovery map is measurable coordinatewise. -/
private lemma measurable_recoverOrthant : Measurable (recoverOrthant (d := d)) := by
  let g : OrthantCube d → Fin d → ℝ := fun y i ↦ -Real.log (y i)
  have hg : Measurable g := by
    refine Measurable.of_eval fun i ↦ ?_
    exact Real.measurable_log.neg.comp (measurable_pi_apply i).subtype_val
  change Measurable (WithLp.toLp 2 ∘ g)
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp hg

/-- After applying `-log` to the compactification, one recovers
`max (x i) 0` in each coordinate. -/
private lemma recoverOrthant_compactifyOrthant_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    recoverOrthant (compactifyOrthant x) i = max (x i) 0 := by
  change -Real.log (Real.exp (-max (x i) 0)) = max (x i) 0
  rw [Real.log_exp]
  ring

/-- The negative inner product with a natural exponent vector is the
coordinate sum of the corresponding negative monomial exponents. -/
private lemma negInner_natCast_eq_sum (n : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    -inner ℝ (natExponentVector (d := d) n) x = ∑ i, -((n i : ℝ) * x i) := by
  rw [PiLp.inner_apply]
  have hterm :
      ∀ i : Fin d, inner ℝ (natExponentVector (d := d) n i) (x i) = (n i : ℝ) * x i := by
    intro i
    rw [natExponentVector_apply]
    -- Normalize the scalar inner product directly in `ℝ` to avoid extra `inner ℝ 1 _` terms.
    simpa using (RCLike.inner_apply' (n i : ℝ) (x i))
  calc
    -- Replace each coordinatewise inner product by the corresponding scalar product.
    -∑ i, inner ℝ (natExponentVector (d := d) n i) (x i)
        = -∑ i, ((n i : ℝ) * x i) := by
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ i, -((n i : ℝ) * x i) := by rw [Finset.sum_neg_distrib]

/-- On the nonnegative orthant, mapping into the cube and then
recovering by `-log` leaves the measure unchanged. -/
private lemma map_recoverOrthant_map_compactifyOrthant_eq_self_of_ae_nonneg
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (hρ_nonneg : ∀ᵐ x ∂ρ, ∀ i, 0 ≤ x i) :
    Measure.map recoverOrthant (Measure.map compactifyOrthant ρ) = ρ := by
  -- First collapse the double pushforward to the composition `recoverOrthant ∘ compactifyOrthant`.
  rw [AEMeasurable.map_map_of_aemeasurable measurable_recoverOrthant.aemeasurable
    continuous_compactifyOrthant.measurable.aemeasurable]
  -- Then use the orthant support to replace `max (x i) 0` by `x i` almost everywhere.
  calc
    Measure.map (recoverOrthant ∘ compactifyOrthant) ρ
        = Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x) ρ := by
            refine Measure.map_congr <| hρ_nonneg.mono fun x hx ↦ ?_
            ext i
            change recoverOrthant (compactifyOrthant x) i = x i
            rw [recoverOrthant_compactifyOrthant_apply]
            exact max_eq_left (hx i)
    _ = ρ := Measure.map_id'

/-- Integrating a cube monomial against the compactified law rewrites
to the Laplace transform at the corresponding natural vector. -/
private lemma integral_cubeMonomial_map_compactifyOrthant_eq_mgf
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ_nonneg : ∀ᵐ x ∂ρ, ∀ i, 0 ≤ x i) (n : Fin d → ℕ) :
    ∫ y, cubeMonomial (d := d) n y ∂Measure.map compactifyOrthant ρ =
      mgf (fun x ↦ -inner ℝ (natExponentVector (d := d) n) x) ρ 1 := by
  rw [ProbabilityTheory.mgf]
  -- Pull the bounded cube monomial back along the compactification map.
  rw [MeasureTheory.integral_map
    continuous_compactifyOrthant.measurable.aemeasurable
    (cubeMonomial (d := d) n).continuous.aestronglyMeasurable]
  -- On the orthant support, the pulled-back monomial is exactly the Laplace kernel.
  refine integral_congr_ae <| hρ_nonneg.mono fun x hx ↦ ?_
  calc
    cubeMonomial (d := d) n (compactifyOrthant x)
        = ∏ i, (Real.exp (-max (x i) 0)) ^ n i := by
            simp [cubeMonomial, compactifyOrthant]
    _ = ∏ i, (Real.exp (-x i)) ^ n i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 2
          rw [max_eq_left (hx i)]
    _ = ∏ i, Real.exp (-((n i : ℝ) * x i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    _ = Real.exp (∑ i, -((n i : ℝ) * x i)) := by
          rw [← Real.exp_sum]
    _ = Real.exp (-inner ℝ (natExponentVector (d := d) n) x) := by
          rw [negInner_natCast_eq_sum]
    _ = (fun ω ↦ Real.exp (1 * -inner ℝ (natExponentVector (d := d) n) ω)) x := by
          simp

/-- Equality of Laplace transforms implies equality of the compactified
pushforward measures on the cube. -/
private lemma map_compactifyOrthant_eq_of_laplace_eq
    (hμ_nonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i)
    (hν_nonneg : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i)
    (hL :
      ∀ t : EuclideanSpace ℝ (Fin d),
        (∀ i, 0 ≤ t i) → mgf (fun x ↦ -inner ℝ t x) μ 1 = mgf (fun x ↦ -inner ℝ t x) ν 1) :
    Measure.map compactifyOrthant μ = Measure.map compactifyOrthant ν := by
  let μc := Measure.map compactifyOrthant μ
  let νc := Measure.map compactifyOrthant ν
  let 𝒞 : Set (BoundedContinuousFunction (OrthantCube d) ℝ) := Set.range (cubeMonomial (d := d))
  have hsep :
      Set.SeparatesPoints
        ((fun f : BoundedContinuousFunction (OrthantCube d) ℝ ↦ (f : OrthantCube d → ℝ)) '' 𝒞) := by
    intro y z hyz
    have hcoord : ∃ i, (y i : ℝ) ≠ (z i : ℝ) := by
      by_contra hcoord
      apply hyz
      ext i
      simpa using not_exists.mp hcoord i
    rcases hcoord with ⟨i, hi⟩
    refine ⟨cubeMonomial (d := d) (Pi.single i 1), ?_, ?_⟩
    · exact ⟨cubeMonomial (d := d) (Pi.single i 1), ⟨Pi.single i 1, rfl⟩, rfl⟩
    · simpa [cubeMonomial, Pi.single_apply] using hi
  have hmul :
      ∀ ⦃f g : BoundedContinuousFunction (OrthantCube d) ℝ⦄,
        f ∈ 𝒞 → g ∈ 𝒞 → f * g ∈ 𝒞 := by
    intro f g hf hg
    rcases hf with ⟨m, rfl⟩
    rcases hg with ⟨n, rfl⟩
    refine ⟨fun i ↦ m i + n i, ?_⟩
    ext y
    simp [cubeMonomial, pow_add, Finset.prod_mul_distrib]
  have hone : (1 : BoundedContinuousFunction (OrthantCube d) ℝ) ∈ 𝒞 := by
    refine ⟨0, ?_⟩
    ext y
    simp [cubeMonomial]
  have hint :
      ∀ ⦃f : BoundedContinuousFunction (OrthantCube d) ℝ⦄,
        f ∈ 𝒞 →
          ∫ y, (f : OrthantCube d → ℝ) y ∂μc =
            ∫ y, (f : OrthantCube d → ℝ) y ∂νc := by
    intro f hf
    rcases hf with ⟨n, rfl⟩
    -- Rewrite both cube integrals back to the Laplace transform hypothesis at the natural vector.
    calc
      ∫ y, cubeMonomial (d := d) n y ∂μc
          = mgf (fun x ↦ -inner ℝ (natExponentVector (d := d) n) x) μ 1 := by
              simpa [μc] using
                integral_cubeMonomial_map_compactifyOrthant_eq_mgf (d := d) (ρ := μ) hμ_nonneg n
      _ = mgf (fun x ↦ -inner ℝ (natExponentVector (d := d) n) x) ν 1 := by
            exact hL (natExponentVector (d := d) n)
              (natExponentVector_nonneg (d := d) n)
      _ = ∫ y, cubeMonomial (d := d) n y ∂νc := by
            simpa [νc] using
              (integral_cubeMonomial_map_compactifyOrthant_eq_mgf
                (d := d) (ρ := ν) hν_nonneg n).symm
  let A := StarAlgebra.adjoin ℝ 𝒞
  let Cmul : Submonoid (BoundedContinuousFunction (OrthantCube d) ℝ) :=
    { carrier := 𝒞
      one_mem' := hone
      mul_mem' := fun hf hg ↦ hmul hf hg }
  have hstar (f : BoundedContinuousFunction (OrthantCube d) ℝ) : star f = f := by
    ext y
    rw [BoundedContinuousFunction.star_apply, star_trivial]
  have hunion : 𝒞 ∪ star 𝒞 = 𝒞 := by
    ext f
    constructor
    · rintro (hf | hf)
      · exact hf
      · have hf' : star f ∈ 𝒞 := hf
        rwa [hstar] at hf'
    · exact Or.inl
  have hA_span : A.toSubalgebra.toSubmodule = Submodule.span ℝ 𝒞 := by
    dsimp [A]
    rw [StarAlgebra.adjoin_eq_span, hunion]
    have hclosure : Submonoid.closure 𝒞 = Cmul := Submonoid.closure_eq Cmul
    rw [hclosure]
    rfl
  have hAsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro y z hyz
    obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := hsep hyz
    let g := BoundedContinuousFunction.toContinuousMapStarₐ ℝ f
    exact ⟨g, ⟨g, StarSubalgebra.mem_map.2 ⟨f, StarAlgebra.subset_adjoin ℝ 𝒞 hf, rfl⟩,
      rfl⟩, hne⟩
  have hspan_int (f) (hf : f ∈ Submodule.span ℝ 𝒞) :
      ∫ y, f y ∂μc =
        ∫ y, f y ∂νc := by
    induction hf using Submodule.span_induction with
    | mem g hg => exact hint hg
    | zero => simp
    | add g h _ _ hg hh =>
        simp only [BoundedContinuousFunction.add_apply,
          integral_add (g.integrable _) (h.integrable _), hg, hh]
    | smul a g _ hg =>
        simp only [BoundedContinuousFunction.smul_apply, integral_smul, hg]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish hAsep fun f hf ↦ ?_
  apply hspan_int
  rw [← hA_span]
  exact hf

/-- Finite measures on `[0, ∞)^d` are determined by their Laplace transforms. If
two finite measures on `ℝ^d` are supported on the nonnegative orthant and have the same Laplace
transform at every nonnegative vector `t`, then the measures are equal. -/
public theorem MeasureTheory.Measure.ext_of_laplaceTransform_eq_on_nonnegativeOrthant
    (hμ_nonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i)
    (hν_nonneg : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i)
    (hL :
      ∀ t : EuclideanSpace ℝ (Fin d),
        (∀ i, 0 ≤ t i) → mgf (fun x ↦ -inner ℝ t x) μ 1 = mgf (fun x ↦ -inner ℝ t x) ν 1) :
    μ = ν := by
  -- Compare the compactified laws on the cube via the separating monomial family.
  have hmap :
      Measure.map compactifyOrthant μ = Measure.map compactifyOrthant ν :=
    map_compactifyOrthant_eq_of_laplace_eq (d := d) hμ_nonneg hν_nonneg hL
  -- Then map back with `-log`; the orthant support shows this recovers the original measures.
  calc
    μ = Measure.map recoverOrthant (Measure.map compactifyOrthant μ) := by
          symm
          exact map_recoverOrthant_map_compactifyOrthant_eq_self_of_ae_nonneg
            (d := d) (ρ := μ) hμ_nonneg
    _ = Measure.map recoverOrthant (Measure.map compactifyOrthant ν) := by rw [hmap]
    _ = ν := map_recoverOrthant_map_compactifyOrthant_eq_self_of_ae_nonneg
          (d := d) (ρ := ν) hν_nonneg

namespace MeasureTheory.FiniteMeasure

/-- For a finite measure on `[0, ∞)` and a nonnegative parameter `t`, evaluating the moment
generating function of the real coercion at `-(t : ℝ)` gives the Laplace integral
against `x ↦ exp (-t x)`. -/
public theorem laplaceTransform_def (μ : FiniteMeasure NNReal) (t : NNReal) :
    mgf ((↑) : NNReal → ℝ) (μ : Measure NNReal) (-(t : ℝ)) =
      ∫ x, Real.exp (-((t : ℝ) * (x : ℝ))) ∂(μ : Measure NNReal) := by
  simp [ProbabilityTheory.mgf, neg_mul]

/-- The map `x ↦ exp (-x)` lands in `[0,1]`. -/
private theorem expNeg_mem_unitInterval (x : NNReal) :
    Real.exp (-(x : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (Real.exp_pos _).le
  · -- Proof comment: the exponent is nonpositive because `x` lies in `[0, ∞)`.
    have hnonpos : -((x : ℝ)) ≤ 0 := by
      linarith [show (0 : ℝ) ≤ (x : ℝ) from x.2]
    exact Real.exp_le_one_iff.mpr hnonpos

/-- The map `x ↦ exp (-x)` from the nonnegative reals into `[0,1]`. -/
private def expNegUnitIntervalMap (x : NNReal) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-(x : ℝ)), expNeg_mem_unitInterval x⟩

/-- The compactifying map `x ↦ exp (-x)` is continuous. -/
private theorem continuous_expNegUnitIntervalMap :
    Continuous expNegUnitIntervalMap := by
  -- Proof comment: the subtype-valued map is continuous because its real-valued coordinate is.
  refine Continuous.subtype_mk ?_ fun x ↦ expNeg_mem_unitInterval x
  exact Real.continuous_exp.comp NNReal.continuous_coe.neg

/-- The compactifying map `x ↦ exp (-x)` is injective. -/
private theorem expNegUnitIntervalMap_injective :
    Function.Injective expNegUnitIntervalMap := by
  intro x y hxy
  -- Proof comment: `Real.exp` is injective, so equality of images forces equality of exponents.
  have hExp : Real.exp (-(x : ℝ)) = Real.exp (-(y : ℝ)) := congrArg Subtype.val hxy
  have hNeg : -((x : ℝ)) = -((y : ℝ)) := Real.exp_injective hExp
  apply NNReal.coe_injective
  linarith

/-- The compactifying map is a measurable embedding. -/
private theorem measurableEmbedding_expNegUnitIntervalMap :
    MeasurableEmbedding expNegUnitIntervalMap :=
  continuous_expNegUnitIntervalMap.measurableEmbedding expNegUnitIntervalMap_injective

/-- The pushforward of a finite measure along `x ↦ exp (-x)`. -/
private def expNegPushforward (μ : FiniteMeasure NNReal) : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  μ.map expNegUnitIntervalMap

/-- The monomial `y ↦ y ^ n` on `[0,1]` is continuous. -/
private theorem continuous_unitIntervalMonomialFun (n : ℕ) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ n) := by
  -- Proof comment: monomials are continuous on `ℝ`, hence on the compact interval subtype.
  exact continuous_subtype_val.pow n

/-- The degree-`n` monomial on `[0,1]` as a bounded continuous function. -/
private def unitIntervalMonomial (n : ℕ) : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    { toFun := fun x ↦ (x : ℝ) ^ n
      continuous_toFun := continuous_unitIntervalMonomialFun n }

/-- The monomial family on `[0,1]`. -/
private def unitIntervalMonomialFamily :
    Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) :=
  Set.range unitIntervalMonomial

/-- Monomials on `[0,1]` separate points. -/
private theorem unitIntervalMonomialsSeparatePoints :
    Set.SeparatesPoints
      ((fun f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ ↦
          (f : Set.Icc (0 : ℝ) 1 → ℝ)) '' unitIntervalMonomialFamily) := by
  intro x y hxy
  -- Proof comment: the degree-`1` monomial is the identity function on `[0,1]`.
  refine ⟨(unitIntervalMonomial 1 : Set.Icc (0 : ℝ) 1 → ℝ), ?_, ?_⟩
  · exact ⟨unitIntervalMonomial 1, ⟨1, rfl⟩, rfl⟩
  · intro hEval
    apply hxy
    apply Subtype.ext
    simpa [unitIntervalMonomial] using hEval

/-- Pushing forward along `x ↦ exp (-x)` turns the `n`th monomial moment
into the Laplace transform at the parameter `n`. -/
private theorem integral_monomial_expNegMap_eq_laplace
    (μ : FiniteMeasure NNReal) (n : ℕ) :
    ∫ y, unitIntervalMonomial n y
        ∂((expNegPushforward μ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
          Measure (Set.Icc (0 : ℝ) 1)) =
      mgf ((↑) : NNReal → ℝ) (μ : Measure NNReal) (-(n : ℝ)) := by
  -- Proof comment: transport the monomial integral across the pushforward and simplify pointwise.
  calc
    ∫ y, unitIntervalMonomial n y
        ∂((expNegPushforward μ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
          Measure (Set.Icc (0 : ℝ) 1)) =
      ∫ x, unitIntervalMonomial n (expNegUnitIntervalMap x) ∂(μ : Measure NNReal) := by
        rw [expNegPushforward, FiniteMeasure.toMeasure_map]
        exact measurableEmbedding_expNegUnitIntervalMap.integral_map (unitIntervalMonomial n)
    _ = ∫ x, Real.exp (-((n : ℝ) * (x : ℝ))) ∂(μ : Measure NNReal) := by
      congr with x
      calc
        unitIntervalMonomial n (expNegUnitIntervalMap x)
            = (Real.exp (-(x : ℝ))) ^ n := by
              simp [unitIntervalMonomial, expNegUnitIntervalMap]
        _ = Real.exp ((n : ℝ) * (-(x : ℝ))) := by
              simpa [mul_comm] using (Real.exp_nat_mul (-(x : ℝ)) n).symm
        _ = Real.exp (-((n : ℝ) * (x : ℝ))) := by ring_nf
    _ = mgf ((↑) : NNReal → ℝ) (μ : Measure NNReal) (-(n : ℝ)) := by
      -- Proof comment: this is exactly the Laplace-transform normalization at the integer parameter `n`.
      simpa using (laplaceTransform_def μ (n : NNReal)).symm

/-- Equality of the pushforwards under `x ↦ exp (-x)` implies equality
of the original finite measures. -/
private theorem eq_of_expNegPushforward_eq {μ ν : FiniteMeasure NNReal}
    (hmap :
      expNegPushforward μ =
        expNegPushforward ν) :
    μ = ν := by
  -- Proof comment: pushforward along a measurable embedding is injective on measures.
  apply FiniteMeasure.toMeasure_injective
  apply measurableEmbedding_expNegUnitIntervalMap.map_injective
  simpa only [expNegPushforward, FiniteMeasure.toMeasure_map] using
    congrArg (fun ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1) ↦ (ρ : Measure (Set.Icc (0 : ℝ) 1))) hmap

/-- The monomial family on `[0,1]` is multiplicatively closed. -/
private theorem unitIntervalMonomialFamily_mul_mem
    ⦃f g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ⦄
    (hf : f ∈ unitIntervalMonomialFamily)
    (hg : g ∈ unitIntervalMonomialFamily) :
    f * g ∈ unitIntervalMonomialFamily := by
  rcases hf with ⟨m, rfl⟩
  rcases hg with ⟨n, rfl⟩
  refine ⟨m + n, ?_⟩
  ext x
  -- Proof comment: multiplying two monomials adds their exponents.
  simp [unitIntervalMonomial, pow_add]

/-- The monomial family on `[0,1]` contains `1`. -/
private theorem one_mem_unitIntervalMonomialFamily :
    (1 : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) ∈ unitIntervalMonomialFamily := by
  refine ⟨0, ?_⟩
  ext x
  simp [unitIntervalMonomial]

/-- Equality of Laplace transforms yields equality of all monomial
integrals for the pushforwards along `x ↦ exp (-x)`. -/
private theorem expNegPushforward_integral_eq_of_mem_unitIntervalMonomialFamily
    {μ ν : FiniteMeasure NNReal}
    (hLaplace :
      ∀ t : NNReal,
        mgf ((↑) : NNReal → ℝ) (μ : Measure NNReal) (-(t : ℝ)) =
          mgf ((↑) : NNReal → ℝ) (ν : Measure NNReal) (-(t : ℝ))) :
    ∀ ⦃f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ⦄,
      f ∈ unitIntervalMonomialFamily →
        ∫ x, (f : Set.Icc (0 : ℝ) 1 → ℝ) x
            ∂((expNegPushforward μ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
              Measure (Set.Icc (0 : ℝ) 1)) =
          ∫ x, (f : Set.Icc (0 : ℝ) 1 → ℝ) x
            ∂((expNegPushforward ν : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
              Measure (Set.Icc (0 : ℝ) 1)) := by
  intro f hf
  rcases hf with ⟨n, rfl⟩
  -- Proof comment: the pushforward moments coincide because they are Laplace values at `n`.
  calc
    ∫ x, (unitIntervalMonomial n : Set.Icc (0 : ℝ) 1 → ℝ) x
        ∂((expNegPushforward μ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
          Measure (Set.Icc (0 : ℝ) 1)) =
      mgf ((↑) : NNReal → ℝ) (μ : Measure NNReal) (-(n : ℝ)) := by
        simpa using integral_monomial_expNegMap_eq_laplace μ n
    _ = mgf ((↑) : NNReal → ℝ) (ν : Measure NNReal) (-(n : ℝ)) := by
        simpa using hLaplace (n : NNReal)
    _ =
      ∫ x, (unitIntervalMonomial n : Set.Icc (0 : ℝ) 1 → ℝ) x
          ∂((expNegPushforward ν : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
            Measure (Set.Icc (0 : ℝ) 1)) := by
        simpa using (integral_monomial_expNegMap_eq_laplace ν n).symm

/-- Two finite measures on `[0, ∞)` are equal exactly when their Laplace transforms
agree at every nonnegative parameter. -/
public theorem ext_iff_laplaceTransform_eq (μ ν : FiniteMeasure NNReal) :
    μ = ν ↔
      ∀ t : NNReal,
        mgf ((↑) : NNReal → ℝ) (μ : Measure NNReal) (-(t : ℝ)) =
          mgf ((↑) : NNReal → ℝ) (ν : Measure NNReal) (-(t : ℝ)) := by
  constructor
  · intro hμν t
    -- Proof comment: equality of measures immediately identifies all Laplace transforms.
    simp [hμν]
  · intro hLaplace
    -- Push both measures to `[0,1]` by `x ↦ exp (-x)` and compare their monomial integrals.
    have hmul :
        ∀ ⦃f g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ⦄,
          f ∈ unitIntervalMonomialFamily →
            g ∈ unitIntervalMonomialFamily →
              f * g ∈ unitIntervalMonomialFamily := by
      intro f g hf hg
      exact unitIntervalMonomialFamily_mul_mem hf hg
    have hone :
        (1 : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) ∈
          unitIntervalMonomialFamily := by
      exact one_mem_unitIntervalMonomialFamily
    have hint :
        ∀ ⦃f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ⦄,
          f ∈ unitIntervalMonomialFamily →
            ∫ x, (f : Set.Icc (0 : ℝ) 1 → ℝ) x
                ∂((expNegPushforward μ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
                  Measure (Set.Icc (0 : ℝ) 1)) =
              ∫ x, (f : Set.Icc (0 : ℝ) 1 → ℝ) x
                ∂((expNegPushforward ν : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
                  Measure (Set.Icc (0 : ℝ) 1)) := by
      exact expNegPushforward_integral_eq_of_mem_unitIntervalMonomialFamily hLaplace
    have hpush :
        expNegPushforward μ =
          expNegPushforward ν :=
      MeasureTheory.FiniteMeasure.ext_of_integral_eq_on_realMulFamily
        unitIntervalMonomialsSeparatePoints hmul hone hint
    exact eq_of_expNegPushforward_eq hpush

end MeasureTheory.FiniteMeasure

namespace MeasureTheory.ProbabilityMeasure

/-- The Laplace kernel on `[0, ∞)` is integrable against every
probability law. -/
public lemma integrable_laplaceKernel (μ : ProbabilityMeasure NNReal) (t : NNReal) :
    Integrable (fun x : NNReal ↦ Real.exp (-((t : ℝ) * (x : ℝ)))) (μ : Measure NNReal) := by
  -- Proof comment: the exponential kernel is bounded by the constant function `1`.
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x
  have hnonneg : 0 ≤ Real.exp (-((t : ℝ) * (x : ℝ))) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  refine Real.exp_le_one_iff.mpr ?_
  have ht : 0 ≤ (t : ℝ) := by positivity
  have hx : 0 ≤ (x : ℝ) := by exact_mod_cast x.2
  nlinarith

/-- The Laplace integral of a probability law on `[0, ∞)` is strictly
positive. -/
public lemma laplaceIntegral_pos (μ : ProbabilityMeasure NNReal) (t : NNReal) :
    0 < ∫ x : NNReal, Real.exp (-((t : ℝ) * (x : ℝ))) ∂(μ : Measure NNReal) := by
  -- Proof comment: the integrand is everywhere positive and integrable.
  simpa using
    (MeasureTheory.integral_exp_pos
      (μ := (μ : Measure NNReal))
      (f := fun x : NNReal ↦ -((t : ℝ) * (x : ℝ)))
      (integrable_laplaceKernel μ t))

/-- The Laplace integral of an additive convolution of probability measures on
`[0, ∞)` is the product of their Laplace integrals at the same parameter. -/
public lemma laplaceIntegral_mul
    (μ ν : ProbabilityMeasure NNReal) (t : NNReal) :
    ∫ x, Real.exp (-((t : ℝ) * (x : ℝ))) ∂((μ * ν : ProbabilityMeasure NNReal) : Measure NNReal) =
      (∫ x, Real.exp (-((t : ℝ) * (x : ℝ))) ∂(μ : Measure NNReal)) *
        ∫ y, Real.exp (-((t : ℝ) * (y : ℝ))) ∂(ν : Measure NNReal) := by
  -- Proof comment: convolution is the pushforward of the product measure under addition, and the
  -- Laplace kernel factorizes across sums.
  rw [ProbabilityMeasure.toMeasure_mul, Measure.conv]
  rw [integral_map_of_stronglyMeasurable measurable_add]
  · calc
      ∫ z : NNReal × NNReal, Real.exp (-((t : ℝ) * ((z.1 + z.2 : NNReal) : ℝ)))
          ∂((μ : Measure NNReal).prod (ν : Measure NNReal)) =
        ∫ z : NNReal × NNReal,
            Real.exp (-((t : ℝ) * (z.1 : ℝ))) * Real.exp (-((t : ℝ) * (z.2 : ℝ)))
            ∂((μ : Measure NNReal).prod (ν : Measure NNReal)) := by
              refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
              rcases z with ⟨x, y⟩
              change
                Real.exp (-((t : ℝ) * (((x + y : NNReal) : ℝ)))) =
                  Real.exp (-((t : ℝ) * (x : ℝ))) * Real.exp (-((t : ℝ) * (y : ℝ)))
              rw [show (((x + y : NNReal) : ℝ)) = (x : ℝ) + (y : ℝ) by rfl]
              rw [mul_add, neg_add, Real.exp_add]
      _ = (∫ x, Real.exp (-((t : ℝ) * (x : ℝ))) ∂(μ : Measure NNReal)) *
            ∫ y, Real.exp (-((t : ℝ) * (y : ℝ))) ∂(ν : Measure NNReal) := by
              simpa using
                (integral_prod_mul
                  (μ := (μ : Measure NNReal))
                  (ν := (ν : Measure NNReal))
                  (f := fun x : NNReal ↦ Real.exp (-((t : ℝ) * (x : ℝ))))
                  (g := fun y : NNReal ↦ Real.exp (-((t : ℝ) * (y : ℝ)))))
  · fun_prop

end MeasureTheory.ProbabilityMeasure
