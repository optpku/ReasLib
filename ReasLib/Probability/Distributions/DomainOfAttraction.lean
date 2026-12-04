/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Defs
public import ReasLib.MeasureTheory.Function.Affine
public import ReasLib.Probability.Convolution
public import ReasLib.Probability.Distributions.Stable
import ReasLib.Probability.Convolution.Real
import ReasLib.Probability.Distributions.ConvergenceOfTypes
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Domains of attraction of real probability laws

A law belongs to the domain of attraction of a target if its convolution
powers converge weakly to the target after centering and division by
positive scales. The normal domain of attraction prescribes the scale
`n^(1 / α)`. A non-Dirac target has a nonempty domain of attraction
exactly when it is stable in the broad sense. Such a stable law belongs
to its own domain of attraction.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 16.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace MeasureTheory.ProbabilityMeasure

/-- The law of the normalized sum `(Sₙ - b n) / a n`, realized as the affine image of the `n`th
convolution power of `ν` with derived multiplier `(a n)⁻¹` and shift `-(a n)⁻¹ * b n`. -/
abbrev normalizedConvolutionLaw
    (ν : ProbabilityMeasure ℝ) (a b : ℕ+ → ℝ) (n : ℕ+) : ProbabilityMeasure ℝ :=
  map (ν ^ (n : ℕ)) (measurable_affineMap (a n)⁻¹ (-(a n)⁻¹ * b n)).aemeasurable

/-- The domain of attraction `Dom(μ)` is the set of probability laws `ν` on
`ℝ` for which some positive affine normalization of the convolution powers of `ν` converges weakly
to `μ`. -/
def domainOfAttraction (μ : ProbabilityMeasure ℝ) : Set (ProbabilityMeasure ℝ) :=
  { ν | ∃ a b : ℕ+ → ℝ,
      (∀ n : ℕ+, 0 < a n) ∧
        Tendsto (fun n : ℕ+ ↦ normalizedConvolutionLaw ν a b n) atTop (𝓝 μ) }

/-- Membership in `domainOfAttraction μ` is equivalent to the existence of positive scaling and
centering sequences whose affinely normalized convolution powers converge weakly to `μ`. -/
theorem mem_domainOfAttraction_iff (μ ν : ProbabilityMeasure ℝ) :
    ν ∈ domainOfAttraction μ ↔
      ∃ a b : ℕ+ → ℝ,
        (∀ n : ℕ+, 0 < a n) ∧
          Tendsto (fun n : ℕ+ ↦ normalizedConvolutionLaw ν a b n) atTop (𝓝 μ) := by
  rfl

/-- For a probability law `μ` and exponent `α`, the normal domain of attraction
consists of those laws whose convolution powers converge to `μ` after centering and division by
`n^(1 / α)`. When `μ` is broadly stable with index `α`, this is the textbook normal domain of
attraction. -/
def normalDomainOfAttraction (μ : ProbabilityMeasure ℝ) (α : ℝ) :
    Set (ProbabilityMeasure ℝ) :=
  { ν | ∃ d : ℕ+ → ℝ,
      Tendsto
        (fun n : ℕ+ ↦
          normalizedConvolutionLaw ν (fun n ↦ (n : ℝ) ^ (1 / α)) d n)
        atTop
        (𝓝 μ) }

/-- Every law in the normal domain of attraction of `μ` lies in the domain of attraction of `μ`. -/
theorem normalDomainOfAttraction_subset_domainOfAttraction
    (μ : ProbabilityMeasure ℝ) (α : ℝ) :
    normalDomainOfAttraction μ α ⊆ domainOfAttraction μ := by
  intro ν hν
  rcases hν with ⟨d, hd⟩
  refine ⟨fun n ↦ (n : ℝ) ^ (1 / α), d, ?_, hd⟩
  intro n
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.pos
  exact Real.rpow_pos_of_pos hn (1 / α)

variable {μ ν : ProbabilityMeasure ℝ}

/-- If `μ ^ n` is obtained from `μ` by an affine map
`x ↦ a n * x + d n` with positive scale, then the corresponding normalized convolution law is
exactly `μ`. -/
lemma normalizedConvolutionLaw_eq_self_of_pow_eq_map
    {a d : ℕ+ → ℝ} (ha : ∀ n : ℕ+, 0 < a n)
    (hpow : ∀ n : ℕ+, μ ^ (n : ℕ) = map μ (measurable_affineMap (a n) (d n)).aemeasurable) :
    ∀ n : ℕ+, normalizedConvolutionLaw μ a d n = μ := by
  intro n
  simpa only [normalizedConvolutionLaw, neg_mul] using
    (eq_map_inverse_affine_of_eq_map_affine (ne_of_gt (ha n)) (hpow n)).symm

/-- The normalization at time `k * n` is obtained from the `k`th
convolution power of the normalization at time `n` by one explicit affine map. -/
lemma normalizedConvolutionLaw_mul
    {a b : ℕ+ → ℝ} (ha : ∀ n : ℕ+, 0 < a n) (k n : ℕ+) :
    normalizedConvolutionLaw ν a b (k * n) =
      map ((normalizedConvolutionLaw ν a b n) ^ (k : ℕ))
        (measurable_affineMap (a n / a (k * n))
          ((((k : ℝ) * b n) - b (k * n)) / a (k * n))).aemeasurable := by
  have han_ne : a n ≠ 0 := ne_of_gt (ha n)
  have hakn_ne : a (k * n) ≠ 0 := ne_of_gt (ha (k * n))
  have hpow :
      ((normalizedConvolutionLaw ν a b n) ^ (k : ℕ)) =
        map (ν ^ ((k * n : ℕ)))
          (measurable_affineMap (a n)⁻¹ (((k : ℝ) * (-(a n)⁻¹ * b n)))).aemeasurable := by
    -- first transport the `k`th convolution power through the time-`n`
    -- normalization, then collapse the iterated convolution power to time `k * n`.
    calc
      ((normalizedConvolutionLaw ν a b n) ^ (k : ℕ))
          = (map (ν ^ (n : ℕ))
              (measurable_affineMap (a n)⁻¹ (-(a n)⁻¹ * b n)).aemeasurable) ^ (k : ℕ) := by
              rfl
      _ = map ((ν ^ (n : ℕ)) ^ (k : ℕ))
            (measurable_affineMap (a n)⁻¹ (((k : ℝ) * (-(a n)⁻¹ * b n)))).aemeasurable := by
              simpa using
                pow_map_affine
                  (ν ^ (n : ℕ)) (a n)⁻¹ (-(a n)⁻¹ * b n) k
      _ = map (ν ^ ((n : ℕ) * (k : ℕ)))
            (measurable_affineMap (a n)⁻¹ (((k : ℝ) * (-(a n)⁻¹ * b n)))).aemeasurable := by
              rw [← pow_mul]
      _ = map (ν ^ ((k * n : ℕ)))
            (measurable_affineMap (a n)⁻¹ (((k : ℝ) * (-(a n)⁻¹ * b n)))).aemeasurable := by
              congr 1
              simp [Nat.mul_comm]
  apply ProbabilityMeasure.toMeasure_injective
  -- compose the block normalization with the normalization already present in the
  -- `k`th power of the time-`n` law, and simplify the affine coefficients to the
  -- `(k * n)`-normalization.
  rw [normalizedConvolutionLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, hpow, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map
    (measurable_affineMap (a n / a (k * n))
      ((((k : ℝ) * b n) - b (k * n)) / a (k * n)))
    (measurable_affineMap (a n)⁻¹ (((k : ℝ) * (-(a n)⁻¹ * b n))))]
  have hcomp :
      ((fun x : ℝ ↦
          (a n / a (k * n)) * x + ((((k : ℝ) * b n) - b (k * n)) / a (k * n))) ∘
        fun x : ℝ ↦ (a n)⁻¹ * x + ((k : ℝ) * (-(a n)⁻¹ * b n))) =
        fun x : ℝ ↦ (a (k * n))⁻¹ * x + -(a (k * n))⁻¹ * b (k * n) := by
    funext x
    dsimp
    field_simp [han_ne, hakn_ne]
    ring
  rw [hcomp]
  rfl

/-- A non-Dirac real probability law is broadly stable if it is the weak limit of positively
normalized convolution powers of a real probability law. -/
theorem isStableInBroadSense_of_mem_domainOfAttraction
    (hμ_nontrivial : ∀ x : ℝ, μ ≠ diracProba x) (hν : ν ∈ domainOfAttraction μ) :
    IsStableInBroadSense μ := by
  rcases (mem_domainOfAttraction_iff μ ν).1 hν with ⟨a, b, ha, hTendsto⟩
  have hAffineLimit :
      ∀ k : ℕ+, ∃ cLim dLim, 0 < cLim ∧
        μ = map (μ ^ (k : ℕ)) (measurable_affineMap cLim dLim).aemeasurable := by
    intro k
    let ηs : ℕ+ → ProbabilityMeasure ℝ := fun n ↦ (normalizedConvolutionLaw ν a b n) ^ (k : ℕ)
    let ξs : ℕ+ → ProbabilityMeasure ℝ := fun n ↦ normalizedConvolutionLaw ν a b (k * n)
    let c : ℕ+ → ℝ := fun n ↦ a n / a (k * n)
    let d : ℕ+ → ℝ := fun n ↦ (((k : ℝ) * b n) - b (k * n)) / a (k * n)
    have hηs : Tendsto ηs atTop (𝓝 (μ ^ (k : ℕ))) := by
      -- the domain-of-attraction limit survives passage to the fixed `k`th power.
      simpa [ηs] using tendsto_pow_of_tendsto (ρ := fun n : ℕ+ ↦ normalizedConvolutionLaw ν a b n)
        hTendsto k
    have hMulNat :
        Tendsto (fun n : ℕ ↦ OrderIso.pnatIsoNat (k * Nat.succPNat n)) atTop atTop := by
      -- multiplication by the fixed block size becomes a strict-monotone nat
      -- reindex after transporting through `ℕ ≃o ℕ+`.
      have hMulNatStrict : StrictMono fun n : ℕ ↦ OrderIso.pnatIsoNat (k * Nat.succPNat n) := by
        intro m n hmn
        exact
          OrderIso.pnatIsoNat.strictMono
            (by
              exact_mod_cast Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hmn) k.pos)
      exact hMulNatStrict.tendsto_atTop
    have hξs : Tendsto ξs atTop (𝓝 μ) := by
      -- the block-normalized sequence is just the original domain witness along the
      -- cofinal subsequence `n ↦ k * n`, expressed on `ℕ` via `OrderIso.pnatIsoNat`.
      have hmul : Tendsto (fun n : ℕ+ ↦ k * n) atTop atTop := by
        simpa only [Function.comp_def, ← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply] using
          OrderIso.pnatIsoNat.symm.tendsto_atTop.comp
            (hMulNat.comp OrderIso.pnatIsoNat.tendsto_atTop)
      exact hTendsto.comp hmul
    have hfac :
        ∀ n : ℕ+, ξs n =
          map (ηs n) (measurable_affineMap (c n) (d n)).aemeasurable := by
      intro n
      -- the block factorization rewrites time `k * n` as an affine image of the
      -- `k`th convolution power of the time-`n` normalization.
      simpa [ηs, ξs, c, d] using
        normalizedConvolutionLaw_mul (ν := ν) (a := a) (b := b) ha k n
    have hc_pos : ∀ n : ℕ+, 0 < c n := by
      intro n
      -- both scaling sequences in the block factorization are positive.
      exact div_pos (ha n) (ha (k * n))
    have hη_nontrivial : ∀ x : ℝ, μ ^ (k : ℕ) ≠ diracProba x :=
      pow_ne_diracProba hμ_nontrivial k
    exact
      exists_pos_affine_of_tendsto
        (ηs := ηs) (ξs := ξs) (η := μ ^ (k : ℕ)) (ξ := μ)
        (c := c) (d := d) hηs hξs hfac hc_pos hη_nontrivial hμ_nontrivial
  choose cLim dLim hcLim_pos hμ_map using hAffineLimit
  refine ⟨hμ_nontrivial, ?_⟩
  refine ⟨fun k ↦ (cLim k)⁻¹, fun k ↦ -((cLim k)⁻¹ * dLim k), ?_, ?_⟩
  · intro k
    -- the inverse affine witnesses inherit nonnegative scales from the positive
    -- limiting scales.
    exact inv_nonneg.mpr (hcLim_pos k).le
  · intro k
    -- invert the affine representation `μ = map (μ ^ k) A` to get the required
    -- broad-stability factorization of `μ ^ k`.
    exact
      eq_map_inverse_affine_of_eq_map_affine
        (hc := ne_of_gt (hcLim_pos k)) (h := hμ_map k)

/-- A broadly stable real probability law belongs to its own domain of attraction. -/
theorem self_mem_domainOfAttraction_of_isStableInBroadSense
    (hμ : IsStableInBroadSense μ) :
    μ ∈ domainOfAttraction μ := by
  rcases IsStableInBroadSense.exists_scale_shift hμ with ⟨a, d, ha_nonneg, hpow⟩
  have ha_pos : ∀ n : ℕ+, 0 < a n :=
    hμ.scale_pos ha_nonneg hpow
  refine (mem_domainOfAttraction_iff μ μ).2 ?_
  refine ⟨a, d, ha_pos, ?_⟩
  have hself : ∀ n : ℕ+, normalizedConvolutionLaw μ a d n = μ :=
    normalizedConvolutionLaw_eq_self_of_pow_eq_map (μ := μ) (a := a) (d := d) ha_pos hpow
  -- the original broad-stability witness already makes every normalized law equal
  -- to `μ`, so the convergence is constant.
  have hselfFun :
      (fun n : ℕ+ ↦ normalizedConvolutionLaw μ a d n) = fun _ : ℕ+ ↦ μ := by
    funext n
    exact hself n
  simp [hselfFun]

/-- For a nontrivial real probability law, the domain of attraction is nonempty if
and only if the law is stable in the broad sense. -/
theorem domainOfAttraction_nonempty_iff_isStableInBroadSense
    (hμ_nontrivial : ∀ x : ℝ, μ ≠ diracProba x) :
    Set.Nonempty (domainOfAttraction μ) ↔ IsStableInBroadSense μ := by
  constructor
  · rintro ⟨ν, hν⟩
    exact isStableInBroadSense_of_mem_domainOfAttraction hμ_nontrivial hν
  · intro hμ
    exact ⟨μ, self_mem_domainOfAttraction_of_isStableInBroadSense hμ⟩

end MeasureTheory.ProbabilityMeasure
