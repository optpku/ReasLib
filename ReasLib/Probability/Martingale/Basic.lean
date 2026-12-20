/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Notation
public import ReasLib.Analysis.Convex.Integral
public import ReasLib.Probability.Process.Filtration
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import ReasLib.Analysis.Convex.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Basic martingale and submartingale lemmas

This module develops the calculus of martingales, submartingales, and supermartingales.
It gives one-step tests in discrete time, reindexing along monotone time maps, and
restriction to smaller filtrations when the process remains adapted. Conditional Jensen's
inequality supplies submartingales from convex transforms, including absolute powers
under the relevant integrability assumptions.

The module also relates expectations to the martingale inequalities, treats centering at
time zero, constructs extensions with a value at infinity using conditional expectations,
and proves uniform integrability for real backward martingales.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 9, 11, and 12.
-/

open ProbabilityTheory
open scoped ProbabilityTheory

namespace MeasureTheory.Submartingale

open scoped MeasureTheory

universe u v

variable {ι : Type u} {Ω : Type v} [Preorder ι]
variable {m0 : MeasurableSpace Ω}
variable {ℱ : Filtration ι m0} {μ : Measure Ω}

/-- On a finite measure space, the pointwise positive part of a real-valued submartingale
`X` shifted by a real constant `a`, given by `max (X i ω - a) 0`, is a submartingale
for the same filtration and measure. -/
public theorem pos_sub_const {X : ι → Ω → ℝ} [IsFiniteMeasure μ]
    (hX : Submartingale X ℱ μ) (a : ℝ) :
    Submartingale ((X - fun _ _ ↦ a)⁺) ℱ μ := by
  simpa using (hX.sub_martingale (martingale_const ℱ μ a)).pos

/-- A globally convex, nondecreasing real transform of a real-valued submartingale on a
probability space is a submartingale if the positive part of the transform is integrable at
each time. -/
public theorem convex_monotone_comp [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hX : Submartingale X ℱ μ) (hφ : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ)
    (hφ_int : ∀ i, Integrable (fun ω ↦ (φ (X i ω))⁺) μ) :
    Submartingale (fun i ω ↦ φ (X i ω)) ℱ μ := by
  have hφ_cont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have hint (i : ι) : Integrable (φ ∘ X i) μ :=
    hφ.integrable_comp_of_posPart (hX.integrable i) (hφ_int i)
  refine ⟨fun i ↦ hφ_cont.comp_stronglyMeasurable (hX.stronglyMeasurable i), ?_, hint⟩
  intro i j hij
  -- Monotonicity transports the submartingale inequality through the transform.
  have hmono : (fun ω ↦ φ (X i ω)) ≤ᵐ[μ] φ ∘ μ[X j | ℱ i] := by
    filter_upwards [hX.ae_le_condExp hij] with ω hω
    exact hφ_mono hω
  exact hmono.trans
    (ConvexOn.map_condExp_le_of_finiteDimensional (ℱ.le i) hφ (hX.integrable j) (hint j))

/-- Sampling a real-valued submartingale along a monotone time map gives a
submartingale for the reindexed filtration and the same measure. -/
public theorem reindex {κ : Type*} [Preorder κ] {X : ι → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (τ : κ → ι) (hτ : Monotone τ) :
    Submartingale (X ∘ τ) (ℱ.reindex τ hτ) μ :=
  ⟨fun j ↦ hX.stronglyAdapted (τ j), fun _ _ hij ↦ hX.ae_le_condExp (hτ hij),
    fun j ↦ hX.integrable (τ j)⟩

end MeasureTheory.Submartingale

namespace MeasureTheory.Supermartingale

universe u v

variable {ι : Type u} {Ω : Type v} [Preorder ι]
variable {m0 : MeasurableSpace Ω}
variable {ℱ : Filtration ι m0} {μ : Measure Ω}

/-- Sampling a real-valued supermartingale along a monotone time map gives a
supermartingale for the reindexed filtration and the same measure. -/
public theorem reindex {κ : Type*} [Preorder κ] {X : ι → Ω → ℝ}
    (hX : Supermartingale X ℱ μ) (τ : κ → ι) (hτ : Monotone τ) :
    Supermartingale (X ∘ τ) (ℱ.reindex τ hτ) μ :=
  ⟨fun j ↦ hX.stronglyAdapted (τ j), fun _ _ hij ↦ hX.condExp_ae_le (hτ hij),
    fun j ↦ hX.integrable (τ j)⟩

end MeasureTheory.Supermartingale

namespace MeasureTheory.Martingale

open scoped MeasureTheory

universe u v

variable {ι : Type u} {Ω : Type v} [Preorder ι]
variable {m0 : MeasurableSpace Ω}
variable {ℱ : Filtration ι m0} {μ : Measure Ω}

/-- Sampling a martingale along a monotone time map gives a martingale for the reindexed
filtration and the same measure. -/
public theorem reindex {κ E : Type*} [Preorder κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → Ω → E} (hX : Martingale X ℱ μ) (τ : κ → ι) (hτ : Monotone τ) :
    Martingale (X ∘ τ) (ℱ.reindex τ hτ) μ := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · exact hX.stronglyAdapted (τ j)
  · exact hX.condExp_ae_eq (hτ hij)

/-- Taking the positive part of a globally convex real function preserves convexity. -/
private lemma convexOn_posPart_comp {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (φ x)⁺) := by
  -- The positive part is the pointwise supremum with the zero function.
  have hsup : ConvexOn ℝ Set.univ (φ ⊔ (fun _ : ℝ ↦ (0 : ℝ))) :=
    hφ.sup (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ Set.univ))
  have heq : (φ ⊔ (fun _ : ℝ ↦ (0 : ℝ))) = fun x ↦ (φ x)⁺ := by
    funext x
    rw [Pi.sup_apply, posPart_def]
  exact heq ▸ hsup

/-- Conditional Jensen bounds a convex transform of a real martingale at an earlier time by
the conditional expectation of the later transform, when its positive part is integrable. -/
private lemma ae_le_condExp_convex_comp [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hφ : ConvexOn ℝ Set.univ φ)
    (hφ_int : ∀ i, Integrable (fun ω ↦ (φ (X i ω))⁺) μ) {i j : ι} (hij : i ≤ j) :
    (fun ω ↦ φ (X i ω)) ≤ᵐ[μ] μ[fun ω ↦ φ (X j ω) | ℱ i] := by
  have hφ_comp_int : Integrable (φ ∘ X j) μ :=
    hφ.integrable_comp_of_posPart (hX.integrable j) (hφ_int j)
  have hJensen :
      (fun ω ↦ φ (μ[X j | ℱ i] ω)) ≤ᵐ[μ] μ[fun ω ↦ φ (X j ω) | ℱ i] :=
    ConvexOn.map_condExp_le_of_finiteDimensional (ℱ.le i) hφ (hX.integrable j) hφ_comp_int
  -- Replace the conditional expectation by the earlier value using the martingale law.
  filter_upwards [hJensen, hX.condExp_ae_eq hij] with ω hJensenω hcond
  simpa [Function.comp_apply, hcond] using hJensenω

/-- A globally convex real transform of a real martingale on a probability space is a
submartingale if the filtration is sigma-finite and the positive part of the transform is
integrable at every time. Positive-part integrability gives full integrability of the transform,
so conditional Jensen applies. -/
public theorem submartingale_convex_comp [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hφ : ConvexOn ℝ Set.univ φ)
    (hφ_int : ∀ i, Integrable (fun ω ↦ (φ (X i ω))⁺) μ) :
    Submartingale (fun i ω ↦ φ (X i ω)) ℱ μ := by
  have hφ_cont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact hφ_cont.comp_stronglyMeasurable (hX.stronglyMeasurable i)
  · intro i j hij
    exact ae_le_condExp_convex_comp hX hφ hφ_int hij
  · intro i
    exact hφ.integrable_comp_of_posPart (hX.integrable i) (hφ_int i)

/-- For a real martingale with a sigma-finite filtration and a globally convex real function
`φ`, integrability of the positive part of `φ ∘ X j` implies integrability of the
positive part of `φ ∘ X i` whenever `i ≤ j`. -/
public theorem integrable_posPart_comp_of_le [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → ℝ} {φ : ℝ → ℝ}
    (hX : Martingale X ℱ μ) (hφ : ConvexOn ℝ Set.univ φ) {i j : ι} (hij : i ≤ j)
    (hφ_j : Integrable (fun ω ↦ (φ (X j ω))⁺) μ) :
    Integrable (fun ω ↦ (φ (X i ω))⁺) μ := by
  have hφ_cont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have hψ : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (φ x)⁺) := convexOn_posPart_comp hφ
  have hψ_cont : Continuous (fun x : ℝ ↦ (φ x)⁺) := continuous_posPart.comp hφ_cont
  have hJensen :
      (fun ω ↦ (φ (μ[X j | ℱ i] ω))⁺) ≤ᵐ[μ] μ[((fun x : ℝ ↦ (φ x)⁺) ∘ X j) | ℱ i] :=
    ConvexOn.map_condExp_le_of_finiteDimensional (ℱ.le i) hψ (hX.integrable j) hφ_j
  have hBound :
      (fun ω ↦ (φ (X i ω))⁺) ≤ᵐ[μ] μ[((fun x : ℝ ↦ (φ x)⁺) ∘ X j) | ℱ i] := by
    filter_upwards [hJensen, hX.condExp_ae_eq hij] with ω hJensenω hcond
    simpa [Function.comp_apply, hcond] using hJensenω
  have hMeas : AEStronglyMeasurable (fun ω ↦ (φ (X i ω))⁺) μ :=
    hψ_cont.comp_aestronglyMeasurable (hX.integrable i).aestronglyMeasurable
  -- The Jensen bound dominates the earlier positive part by an integrable conditional expectation.
  exact Integrable.mono_nonneg integrable_condExp hMeas
    (Filter.Eventually.of_forall fun _ ↦ posPart_nonneg _) hBound

/-- For a real martingale on a probability space with a sigma-finite filtration and a greatest
time index, integrability of the positive part of a globally convex real transform at that
index implies integrability of that positive part at every time. The earlier positive part is
bounded by the conditional expectation of the terminal positive part by Jensen's inequality. -/
public theorem integrable_posPart_comp_of_top [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → ℝ} {φ : ℝ → ℝ} [OrderTop ι] [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hφ : ConvexOn ℝ Set.univ φ)
    (hφ_top : Integrable (fun ω ↦ (φ (X ⊤ ω))⁺) μ) :
    ∀ i, Integrable (fun ω ↦ (φ (X i ω))⁺) μ :=
  fun _ ↦ hX.integrable_posPart_comp_of_le hφ le_top hφ_top

/-- For a real martingale on a probability space with a sigma-finite filtration and a real
exponent `p ≥ 1`, the process `(i, ω) ↦ |X i ω| ^ p` is a submartingale if its value is
integrable at every time. This uses convexity of the absolute real power. -/
public theorem submartingale_abs_rpow [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → ℝ} {p : ℝ} [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hp : 1 ≤ p)
    (hXp : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ) :
    Submartingale (fun i ω ↦ |X i ω| ^ p) ℱ μ := by
  refine hX.submartingale_convex_comp (Real.convexOn_abs_rpow p hp) ?_
  intro i
  have hpos (ω : Ω) : (|X i ω| ^ p)⁺ = |X i ω| ^ p :=
    posPart_eq_self.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  simpa only [hpos] using hXp i

/-- The pointwise absolute value of a real martingale is a submartingale for the same
filtration and measure. -/
public theorem submartingale_abs {X : ι → Ω → ℝ} (hX : Martingale X ℱ μ) :
    Submartingale (fun i ω ↦ |X i ω|) ℱ μ := by
  -- Proof comment: on `ℝ`, `|x| = x ⊔ (-x)`, and the supremum of two submartingales is again a
  -- submartingale.
  have habs : (fun i ω ↦ |X i ω|) = X ⊔ -X := by
    funext i ω
    change |X i ω| = max (X i ω) (-X i ω)
    exact abs_eq_max_neg
  rw [habs]
  exact hX.submartingale.sup hX.neg.submartingale

end MeasureTheory.Martingale

namespace MeasureTheory

open scoped MeasureTheory

universe u v

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ℱ : Filtration ℤ m0} {f : ℤ → Ω → E}

/-- A strongly adapted, integrable process indexed by `ℤ` on a finite measure space is a
martingale if its current value almost everywhere equals the conditional expectation of its next
value given the current filtration level. -/
public theorem Martingale.of_int_succ (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, f i =ᵐ[μ] μ[f (i + 1) | ℱ i]) :
    Martingale f ℱ μ := by
  refine ⟨hadp, fun i j hij ↦ ?_⟩
  induction j, hij using Int.leInduction with
  | base =>
      refine ae_of_all _ fun _ ↦ ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)]
  | succ k hik hk =>
      filter_upwards [hk, condExp_congr_ae (hf k), ℱ.condExp_condExp (f (k + 1)) hik]
        with ω hω₁ hω₂ hω₃
      rw [← hω₁, hω₂, hω₃]

variable [PartialOrder E] [IsOrderedAddMonoid E] [ClosedIciTopology E] [IsOrderedModule ℝ E]

/-- A strongly adapted, integrable process indexed by `ℤ` on a finite measure space is a
submartingale if its current value is almost everywhere at most the conditional expectation of
its next value given the current filtration level. -/
public theorem Submartingale.of_int_succ (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, f i ≤ᵐ[μ] μ[f (i + 1) | ℱ i]) :
    Submartingale f ℱ μ := by
  refine ⟨hadp, fun i j hij ↦ ?_, hint⟩
  induction j, hij using Int.leInduction with
  | base =>
      refine ae_of_all _ fun _ ↦ ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)]
  | succ k hik hk =>
      filter_upwards [hk, condExp_mono (hint k) integrable_condExp (hf k),
        ℱ.condExp_condExp (f (k + 1)) hik] with ω hω₁ hω₂ hω₃
      grw [hω₁, hω₂, hω₃]

/-- A strongly adapted, integrable process indexed by `ℤ` on a finite measure space is a
supermartingale if the conditional expectation of its next value given the current filtration
level is almost everywhere at most its current value. -/
public theorem Supermartingale.of_int_succ (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, μ[f (i + 1) | ℱ i] ≤ᵐ[μ] f i) :
    Supermartingale f ℱ μ := by
  rw [← neg_neg f]
  refine (Submartingale.of_int_succ hadp.neg (fun i ↦ (hint i).neg) fun i ↦
    Filter.EventuallyLE.trans ?_ (condExp_neg ..).symm.le).neg
  filter_upwards [hf i] with x hx using neg_le_neg hx

end MeasureTheory

namespace MeasureTheory

open Filter
open scoped MeasureTheory

universe u v

section

variable {ι : Type u} {Ω : Type v} [Preorder ι]
variable {m0 : MeasurableSpace Ω}
variable {ℱ : Filtration ι m0} {μ : Measure Ω}
variable {X Y : ι → Ω → ℝ}

/-- For a finite nonzero measure and any filtration, a deterministic real path is a
submartingale exactly when its values are nondecreasing. -/
public theorem submartingale_const_path_iff [IsFiniteMeasure μ] [hμ : NeZero μ] (a : ι → ℝ) :
    Submartingale (fun i _ ↦ a i) ℱ μ ↔ Monotone a := by
  constructor
  · intro h i j hij
    have hle := h.ae_le_condExp hij
    change (fun _ : Ω ↦ a i) ≤ᵐ[μ] μ[fun _ : Ω ↦ a j | ℱ i] at hle
    rw [condExp_const (ℱ.le i) (a j)] at hle
    obtain ⟨_, hpoint⟩ := hle.exists
    exact hpoint
  · intro ha
    refine ⟨stronglyAdapted_const' ℱ a, ?_, fun i ↦ integrable_const (a i)⟩
    intro i j hij
    change (fun _ : Ω ↦ a i) ≤ᵐ[μ] μ[fun _ : Ω ↦ a j | ℱ i]
    rw [condExp_const (ℱ.le i) (a j)]
    exact Filter.Eventually.of_forall fun _ ↦ ha hij

/-- A real-valued process is a supermartingale exactly when its pointwise negative
is a submartingale for the same filtration and measure. -/
public theorem supermartingale_iff_neg_submartingale :
    Supermartingale X ℱ μ ↔ Submartingale (-X) ℱ μ := by
  constructor
  · intro hX
    -- Negation converts the supermartingale inequality into the submartingale inequality.
    simpa using hX.neg
  · intro hX
    -- Negating back recovers the original process.
    simpa using hX.neg

/-- A real linear combination of two martingales for the same filtration and measure
is a martingale. -/
public theorem Martingale.linear_combination (hX : Martingale X ℱ μ) (hY : Martingale Y ℱ μ)
    (a b : ℝ) :
    Martingale (a • X + b • Y) ℱ μ := by
  -- Scale each martingale and then add the two resulting martingales.
  exact (hX.smul a).add (hY.smul b)

/-- A nonnegative real linear combination of two supermartingales for the same filtration
and measure is a supermartingale. -/
public theorem Supermartingale.nonneg_linear_combination (hX : Supermartingale X ℱ μ)
    (hY : Supermartingale Y ℱ μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Supermartingale (a • X + b • Y) ℱ μ := by
  -- Nonnegative scalar multiples preserve the supermartingale property, and sums do as well.
  exact (hX.smul_nonneg ha).add (hY.smul_nonneg hb)

/-- The pointwise minimum of two real-valued supermartingales for the same filtration
and measure is a supermartingale. -/
public theorem Supermartingale.inf (hX : Supermartingale X ℱ μ) (hY : Supermartingale Y ℱ μ) :
    Supermartingale (X ⊓ Y) ℱ μ := by
  -- Pass to the negatives, take the pointwise supremum there, and negate back.
  have hsup : Submartingale ((-X) ⊔ (-Y)) ℱ μ := hX.neg.sup hY.neg
  simpa [neg_sup] using hsup.neg

end

section

variable {Ω : Type v} {m0 : MeasurableSpace Ω}
variable {𝒢 : Filtration ℕ m0} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

section Centering

open scoped NNReal Topology

variable {ℱ : Filtration ℕ m0}

/-- The centered process subtracts the initial value from each value along the same
sample path. -/
@[expose]
public def centeredProcess (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω ↦ X n ω - X 0 ω

/-- The centered process is zero at time zero. -/
@[simp] public lemma centeredProcess_zero (X : ℕ → Ω → ℝ) :
    centeredProcess X 0 = 0 := by
  -- the centering subtracts the initial value from itself at time `0`.
  ext ω
  simp [centeredProcess]

/-- Subtracting the initial value preserves each one-step increment. -/
public lemma centeredProcess_sub_eq (X : ℕ → Ω → ℝ) (n : ℕ) :
    centeredProcess X (n + 1) - centeredProcess X n = fun ω ↦ X (n + 1) ω - X n ω := by
  -- the initial offset cancels in the consecutive difference.
  ext ω
  simp [centeredProcess]

/-- Subtracting the initial random value of a real martingale gives a martingale for
the same sigma-finite filtration and measure. -/
public lemma Martingale.centered [SigmaFiniteFiltration μ ℱ]
    (hX : Martingale X ℱ μ) :
    Martingale (centeredProcess X) ℱ μ := by
  -- subtract the constant path `X 0` from the original martingale.
  simpa [centeredProcess] using!
    hX.sub (martingale_const_fun ℱ μ (hX.stronglyMeasurable 0) (hX.integrable 0))

/-- If a real process has increments bounded in absolute value by `R` almost surely,
its centered value at time `n` is bounded in absolute value by `n * R` almost surely. -/
public lemma centeredProcess_abs_le_of_bdd_difference
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ n, ∀ᵐ ω ∂μ, |centeredProcess X n ω| ≤ n * R := by
  intro n
  induction n with
  | zero =>
      -- the centered process vanishes at time `0`.
      filter_upwards with ω
      simp [centeredProcess]
  | succ n ih =>
      -- the next centered value is the previous one plus one bounded increment.
      filter_upwards [ih, ae_all_iff.1 hbdd n] with ω hω hnω
      have habs :
          |centeredProcess X n ω + (X (n + 1) ω - X n ω)| ≤
            |centeredProcess X n ω| + |X (n + 1) ω - X n ω| := by
        refine abs_le.2 ?_
        constructor <;> linarith [neg_abs_le (centeredProcess X n ω),
          le_abs_self (centeredProcess X n ω), neg_abs_le (X (n + 1) ω - X n ω),
          le_abs_self (X (n + 1) ω - X n ω)]
      calc
        |centeredProcess X (n + 1) ω|
            = |centeredProcess X n ω + (X (n + 1) ω - X n ω)| := by
                simp [centeredProcess]
        _ ≤ |centeredProcess X n ω| + |X (n + 1) ω - X n ω| := habs
        _ ≤ n * R + R := add_le_add hω hnω
        _ ≤ ((n : ℝ) + 1) * R := by
              nlinarith
        _ = (((n + 1 : ℕ) : ℝ) * (R : ℝ)) := by
              norm_num

/-- On a probability space, a real martingale with almost surely uniformly bounded
increments has square-integrable centered values at each deterministic time. -/
public lemma Martingale.memLp_two_centered_of_bdd_difference [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ n, MemLp (centeredProcess X n) 2 μ := by
  intro n
  let hCentered : Martingale (centeredProcess X) ℱ μ :=
    hX.centered
  -- the stagewise deterministic bound from the bounded increments puts the
  -- centered path into every `Lᵖ`, in particular into `L²`.
  refine MemLp.of_bound (((hCentered.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable)
    (n * R) ?_
  simpa [Real.norm_eq_abs] using centeredProcess_abs_le_of_bdd_difference (X := X) hbdd n

/-- A real path converges to a finite limit if and only if its centered path does. -/
public lemma centeredProcess_exists_tendsto_iff (X : ℕ → Ω → ℝ) (ω : Ω) :
    (∃ c : ℝ, Tendsto (fun n ↦ centeredProcess X n ω) atTop (𝓝 c)) ↔
      ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c + X 0 ω, ?_⟩
    -- add back the constant initial value to recover the original martingale.
    have hconst : Tendsto (fun _ : ℕ ↦ X 0 ω) atTop (𝓝 (X 0 ω)) := tendsto_const_nhds
    refine Tendsto.congr' ?_ (hc.add hconst)
    exact Filter.Eventually.of_forall fun n ↦ by
      simp [centeredProcess, sub_eq_add_neg, add_left_comm, add_comm]
  · rintro ⟨c, hc⟩
    refine ⟨c - X 0 ω, ?_⟩
    -- subtract the same constant from the limit and from every stage.
    have hconst : Tendsto (fun _ : ℕ ↦ X 0 ω) atTop (𝓝 (X 0 ω)) := tendsto_const_nhds
    refine Tendsto.congr' ?_ (hc.sub hconst)
    exact Filter.Eventually.of_forall fun n ↦ by
      simp [centeredProcess]

end Centering

/-- If the expectation of a discrete-time supermartingale at time `T` is at least its
initial expectation, then the conditional expectation of its terminal value given the
filtration at any time `r ≤ T` equals its value at `r` almost surely. -/
public theorem Supermartingale.condExp_terminal_ae_eq_of_expectation_ge [SigmaFiniteFiltration μ 𝒢]
    (hX : Supermartingale X 𝒢 μ) {T r : ℕ} (hrT : r ≤ T) (hEX : μ[X T] ≥ μ[X 0]) :
    μ[X T | 𝒢 r] =ᵐ[μ] X r := by
  -- The supermartingale property gives the pointwise inequality between the two random variables.
  have hle : μ[X T | 𝒢 r] ≤ᵐ[μ] X r := hX.condExp_ae_le hrT
  -- Their expectations must coincide because the supermartingale expectations can only decrease.
  have hTr_le : μ[X T] ≤ μ[X r] := by
    simpa [setIntegral_univ] using hX.setIntegral_le hrT MeasurableSet.univ
  have hr0_le : μ[X r] ≤ μ[X 0] := by
    simpa [setIntegral_univ] using hX.setIntegral_le (Nat.zero_le r) MeasurableSet.univ
  have hTr : μ[X T] = μ[X r] := le_antisymm hTr_le (hr0_le.trans hEX)
  have hIntegralEq : ∫ ω, μ[X T | 𝒢 r] ω ∂μ = ∫ ω, X r ω ∂μ := by
    calc
      ∫ ω, μ[X T | 𝒢 r] ω ∂μ = μ[X T] := by
        simpa using integral_condExp (𝒢.le r) (μ := μ) (f := X T)
      _ = μ[X r] := hTr
      _ = ∫ ω, X r ω ∂μ := by
        rfl
  -- Equality of expectations upgrades the a.e. inequality to a.e. equality.
  exact (integral_eq_iff_of_ae_le integrable_condExp (hX.integrable r) hle).mp hIntegralEq

/-- If the expectation of a discrete-time supermartingale at time `T` is at least its
initial expectation, then for `s ≤ t ≤ T` the conditional expectation of its value
at `t` given the filtration at `s` equals its value at `s` almost surely. -/
public theorem Supermartingale.condExp_ae_eq_of_expectation_ge [SigmaFiniteFiltration μ 𝒢]
    (hX : Supermartingale X 𝒢 μ) {T s t : ℕ} (hst : s ≤ t) (htT : t ≤ T)
    (hEX : μ[X T] ≥ μ[X 0]) :
    μ[X t | 𝒢 s] =ᵐ[μ] X s := by
  -- First identify both `X t` and `X s` with the terminal conditional expectations from time `T`.
  have ht : μ[X T | 𝒢 t] =ᵐ[μ] X t :=
    Supermartingale.condExp_terminal_ae_eq_of_expectation_ge hX htT hEX
  have hs : μ[X T | 𝒢 s] =ᵐ[μ] X s :=
    Supermartingale.condExp_terminal_ae_eq_of_expectation_ge hX (Nat.le_trans hst htT) hEX
  -- Then rewrite through the tower property for conditional expectation.
  calc
    μ[X t | 𝒢 s] =ᵐ[μ] μ[μ[X T | 𝒢 t] | 𝒢 s] := by
      exact condExp_congr_ae ht.symm
    _ =ᵐ[μ] μ[X T | 𝒢 s] :=
      𝒢.condExp_condExp (X T) hst
    _ =ᵐ[μ] X s := hs

/-- A discrete-time supermartingale is a martingale if its expectation is at least its
initial expectation at every time in a sequence tending to infinity. -/
public theorem Supermartingale.martingale_of_expectation_ge_along_subsequence
    [SigmaFiniteFiltration μ 𝒢] (hX : Supermartingale X 𝒢 μ) {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hEX : ∀ N, μ[X (T N)] ≥ μ[X 0]) :
    Martingale X 𝒢 μ := by
  refine ⟨hX.stronglyAdapted, ?_⟩
  intro s t hst
  -- Choose a subsequence horizon that lies beyond the requested time `t`.
  obtain ⟨N, -, htN⟩ := Filter.exists_le_of_tendsto_atTop hT 0 t
  -- The finite-horizon equality theorem at time `T N` gives the martingale identity.
  exact Supermartingale.condExp_ae_eq_of_expectation_ge hX hst htN (hEX N)

end

section

variable {ι : Type u} {Ω : Type v} [Preorder ι]
variable {m0 : MeasurableSpace Ω}
variable {ℱ : Filtration ι m0} {μ : Measure Ω}
variable [SigmaFiniteFiltration μ ℱ]
variable {X : ι → Ω → ℝ}

/-- The expectations of a real-valued martingale for a sigma-finite filtration agree
at any two times `s ≤ t`. -/
public theorem martingale_expectation_eq (hX : Martingale X ℱ μ) {s t : ι} (hst : s ≤ t) :
    μ[X s] = μ[X t] := by
  simpa [setIntegral_univ] using hX.setIntegral_eq hst MeasurableSet.univ

/-- The expectation of a real-valued submartingale for a sigma-finite filtration is
monotone in time. -/
public theorem submartingale_expectation_monotone (hX : Submartingale X ℱ μ) :
    Monotone fun t ↦ μ[X t] := by
  intro s t hst
  simpa [setIntegral_univ] using hX.setIntegral_le hst MeasurableSet.univ

/-- The expectation of a real-valued supermartingale for a sigma-finite filtration is
antitone in time. -/
public theorem supermartingale_expectation_antitone (hX : Supermartingale X ℱ μ) :
    Antitone fun t ↦ μ[X t] := by
  intro s t hst
  simpa [setIntegral_univ] using hX.setIntegral_le hst MeasurableSet.univ

end

section

variable {Ω : Type u} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- On a finite measure space, a strongly adapted discrete process with values in a real Banach
space extends to a martingale on `ℕ∞` if the terminal value is integrable, strongly
measurable for `⨆ n, ℱ n`, and its conditional expectation given `ℱ n` agrees almost
everywhere with `X n` for each finite time `n`. -/
public theorem martingale_withInfinity_of_ae_eq_condExp
    [IsFiniteMeasure μ]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {Xinf : Ω → E}
    (hadp : StronglyAdapted ℱ X) (hXinfm : StronglyMeasurable[⨆ n, ℱ n] Xinf)
    (hXinfint : Integrable Xinf μ)
    (hcond : ∀ n : ℕ, μ[Xinf | ℱ n] =ᵐ[μ] X n) :
    Martingale
      (show ℕ∞ → Ω → E from ENat.recTopCoe Xinf X)
      (ℱ.withInfinity) μ := by
  refine ⟨hadp.withInfinity hXinfm, ?_⟩
  intro i j hij
  -- Proof comment: split the index comparison into finite-finite, finite-`∞`, and `∞`-`∞`
  -- cases; the tower property handles the finite-finite branch.
  cases i using ENat.recTopCoe with
  | top =>
      cases j using ENat.recTopCoe with
      | top =>
          simpa only [Filtration.withInfinity_top, ENat.recTopCoe_top] using
            (Filter.EventuallyEq.of_eq
              (condExp_of_stronglyMeasurable
                ((ℱ.withInfinity).le ⊤)
                hXinfm
                hXinfint))
      | coe j =>
          have : False := by
            simp at hij
          exact this.elim
  | coe i =>
      cases j using ENat.recTopCoe with
      | top =>
          simpa only [Filtration.withInfinity_coe, ENat.recTopCoe_top, ENat.recTopCoe_natCast] using hcond i
      | coe j =>
          have hij' : i ≤ j := by
            simpa using hij
          -- Proof comment: rewrite `X j` using the terminal conditional expectation and then
          -- collapse the nested conditional expectations by the filtration tower property.
          simpa only [Filtration.withInfinity_coe, ENat.recTopCoe_natCast] using
            ((condExp_congr_ae (hcond j).symm).trans
              ((ℱ.condExp_condExp Xinf hij').trans (hcond i)))

/-- A real-valued discrete submartingale on a finite measure space extends to `ℕ∞` if its
terminal value is integrable and strongly measurable for `⨆ n, ℱ n`, and at each finite
time its conditional expectation given `ℱ n` almost everywhere bounds `X n` from above. -/
public theorem Submartingale.withInfinity_of_ae_le_condExp
    [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {Xinf : Ω → ℝ}
    (hX : Submartingale X ℱ μ) (hXinfm : StronglyMeasurable[⨆ n, ℱ n] Xinf)
    (hXinfint : Integrable Xinf μ)
    (hcond : ∀ n : ℕ, X n ≤ᵐ[μ] μ[Xinf | ℱ n]) :
    Submartingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe Xinf X)
      (ℱ.withInfinity) μ := by
  refine ⟨hX.stronglyAdapted.withInfinity hXinfm, ?_, ?_⟩
  · intro i j hij
    -- Proof comment: finite-finite comes from `hX`, finite-`∞` is the hypothesis, and
    -- `∞`-`∞` is the self-conditioning identity at `ℱ∞`.
    cases i using ENat.recTopCoe with
    | top =>
        cases j using ENat.recTopCoe with
        | top =>
            simpa only [Filtration.withInfinity_top, ENat.recTopCoe_top] using
              (Filter.EventuallyEq.of_eq
                (condExp_of_stronglyMeasurable
                  ((ℱ.withInfinity).le ⊤)
                  hXinfm
                  hXinfint)).symm.le
        | coe j =>
            have : False := by
              simp at hij
            exact this.elim
    | coe i =>
        cases j using ENat.recTopCoe with
        | top =>
            simpa only [Filtration.withInfinity_coe, ENat.recTopCoe_top, ENat.recTopCoe_natCast] using hcond i
        | coe j =>
            have hij' : i ≤ j := by
              simpa using hij
            simpa only [Filtration.withInfinity_coe, ENat.recTopCoe_natCast] using hX.ae_le_condExp hij'
  · intro i
    -- Proof comment: the finite slices stay integrable from the original submartingale, and the
    -- terminal slice uses the supplied integrability hypothesis.
    cases i using ENat.recTopCoe with
    | top =>
        simpa using hXinfint
    | coe n =>
        simpa using hX.integrable n

/-- A real-valued discrete supermartingale on a finite measure space extends to `ℕ∞` if its
terminal value is integrable and strongly measurable for `⨆ n, ℱ n`, and at each finite
time its conditional expectation given `ℱ n` is almost everywhere at most `X n`. -/
public theorem Supermartingale.withInfinity_of_condExp_ae_le
    [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {Xinf : Ω → ℝ}
    (hX : Supermartingale X ℱ μ) (hXinfm : StronglyMeasurable[⨆ n, ℱ n] Xinf)
    (hXinfint : Integrable Xinf μ)
    (hcond : ∀ n : ℕ, μ[Xinf | ℱ n] ≤ᵐ[μ] X n) :
    Supermartingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe Xinf X)
      (ℱ.withInfinity) μ := by
  refine ⟨hX.stronglyAdapted.withInfinity hXinfm, ?_, ?_⟩
  · intro i j hij
    -- Proof comment: finite-finite comes from `hX`, finite-`∞` is the hypothesis, and
    -- `∞`-`∞` again follows from self-conditioning at the terminal sigma-algebra.
    cases i using ENat.recTopCoe with
    | top =>
        cases j using ENat.recTopCoe with
        | top =>
            simpa only [Filtration.withInfinity_top, ENat.recTopCoe_top] using
              (Filter.EventuallyEq.of_eq
                (condExp_of_stronglyMeasurable
                  ((ℱ.withInfinity).le ⊤)
                  hXinfm
                  hXinfint)).le
        | coe j =>
            have : False := by
              simp at hij
            exact this.elim
    | coe i =>
        cases j using ENat.recTopCoe with
        | top =>
            simpa only [Filtration.withInfinity_coe, ENat.recTopCoe_top, ENat.recTopCoe_natCast] using hcond i
        | coe j =>
            have hij' : i ≤ j := by
              simpa using hij
            simpa only [Filtration.withInfinity_coe, ENat.recTopCoe_natCast] using hX.condExp_ae_le hij'
  · intro i
    -- Proof comment: integrability is inherited from the finite-time supermartingale and from
    -- the supplied terminal-value integrability.
    cases i using ENat.recTopCoe with
    | top =>
        simpa using hXinfint
    | coe n =>
        simpa using hX.integrable n

end

section

variable {ι : Type u} [Preorder ι]
variable {Ω : Type v} {m0 : MeasurableSpace Ω}
variable {ℱ 𝒢 : Filtration ι m0} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {X : ι → Ω → ℝ}

-- Proof sketch: combine the tower property
-- `μ[μ[X t | 𝒢 s] | ℱ s] = μ[X t | ℱ s]` with the martingale identity for `𝒢`, and use the
-- `ℱ s`-measurability of `X s` coming from the assumed adaptation to `ℱ`.
/-- For a finite measure, a real-valued martingale for a filtration `𝒢`
is a martingale for a smaller filtration `ℱ ≤ 𝒢` if the process is adapted to `ℱ`. -/
public theorem martingale_of_le_filtration (hℱ𝒢 : ℱ ≤ 𝒢) (hX : Martingale X 𝒢 μ)
    (hXad : Adapted ℱ X) :
    Martingale X ℱ μ := by
  refine ⟨hXad.stronglyAdapted, ?_⟩
  intro s t hst
  -- Rewrite the smaller conditional expectation through the larger filtration.
  have htower : μ[X t | ℱ s] =ᵐ[μ] μ[μ[X t | 𝒢 s] | ℱ s] :=
    (condExp_condExp_of_le (hℱ𝒢 s) (𝒢.le s)).symm
  -- Replace the inner conditional expectation using the martingale property for `𝒢`.
  have hlarge : μ[μ[X t | 𝒢 s] | ℱ s] =ᵐ[μ] μ[X s | ℱ s] :=
    condExp_congr_ae (hX.condExp_ae_eq hst)
  -- Collapse the self-conditioning term because `X s` is already `ℱ s`-measurable.
  have hself : μ[X s | ℱ s] =ᵐ[μ] X s :=
    Filter.EventuallyEq.of_eq <|
      condExp_of_stronglyMeasurable (ℱ.le s) (hXad.stronglyAdapted s) (hX.integrable s)
  exact htower.trans (hlarge.trans hself)

-- Proof sketch: apply the tower property to rewrite `μ[X t | ℱ s]` as
-- `μ[μ[X t | 𝒢 s] | ℱ s]`, use the `𝒢`-submartingale inequality inside the inner conditional
-- expectation, then collapse `μ[X s | ℱ s]` to `X s` using adaptation to `ℱ`.
/-- For a finite measure, a real-valued submartingale for a filtration `𝒢`
is a submartingale for a smaller filtration `ℱ ≤ 𝒢` if the process is adapted to `ℱ`. -/
public theorem submartingale_of_le_filtration (hℱ𝒢 : ℱ ≤ 𝒢) (hX : Submartingale X 𝒢 μ)
    (hXad : Adapted ℱ X) :
    Submartingale X ℱ μ := by
  refine ⟨hXad.stronglyAdapted, ?_, hX.integrable⟩
  intro s t hst
  -- Rewrite the target conditional expectation through the larger filtration.
  have htower : μ[μ[X t | 𝒢 s] | ℱ s] =ᵐ[μ] μ[X t | ℱ s] :=
    condExp_condExp_of_le (hℱ𝒢 s) (𝒢.le s)
  -- Condition the large-filtration inequality down to `ℱ s`.
  have hmono : μ[X s | ℱ s] ≤ᵐ[μ] μ[μ[X t | 𝒢 s] | ℱ s] :=
    condExp_mono (hX.integrable s) integrable_condExp (hX.ae_le_condExp hst)
  -- Identify `X s` with its conditional expectation because the process is `ℱ`-adapted.
  have hself : μ[X s | ℱ s] =ᵐ[μ] X s :=
    Filter.EventuallyEq.of_eq <|
      condExp_of_stronglyMeasurable (ℱ.le s) (hXad.stronglyAdapted s) (hX.integrable s)
  exact hself.symm.le.trans (hmono.trans_eq htower)

-- Proof sketch: rewrite `μ[X t | ℱ s]` by conditioning first with respect to `𝒢 s`, use the
-- `𝒢`-supermartingale inequality, and then identify `μ[X s | ℱ s]` with `X s` from the
-- adaptation hypothesis.
/-- For a finite measure, a real-valued supermartingale for a filtration `𝒢`
is a supermartingale for a smaller filtration `ℱ ≤ 𝒢` if the process is adapted to `ℱ`. -/
public theorem supermartingale_of_le_filtration (hℱ𝒢 : ℱ ≤ 𝒢) (hX : Supermartingale X 𝒢 μ)
    (hXad : Adapted ℱ X) :
    Supermartingale X ℱ μ := by
  refine ⟨hXad.stronglyAdapted, ?_, hX.integrable⟩
  intro s t hst
  -- Rewrite the smaller conditional expectation through the larger filtration.
  have htower : μ[X t | ℱ s] =ᵐ[μ] μ[μ[X t | 𝒢 s] | ℱ s] :=
    (condExp_condExp_of_le (hℱ𝒢 s) (𝒢.le s)).symm
  -- Condition the large-filtration supermartingale inequality down to `ℱ s`.
  have hmono : μ[μ[X t | 𝒢 s] | ℱ s] ≤ᵐ[μ] μ[X s | ℱ s] :=
    condExp_mono integrable_condExp (hX.integrable s) (hX.condExp_ae_le hst)
  -- Collapse the self-conditioning term using the small-filtration adaptation.
  have hself : μ[X s | ℱ s] =ᵐ[μ] X s :=
    Filter.EventuallyEq.of_eq <|
      condExp_of_stronglyMeasurable (ℱ.le s) (hXad.stronglyAdapted s) (hX.integrable s)
  exact htower.le.trans (hmono.trans_eq hself)

-- Proof sketch: the natural filtration of `X` is contained in `ℱ` by
-- `adapted_iff_natural_le`, using the strong measurability obtained from `hX.stronglyAdapted`;
-- then apply
-- `martingale_of_le_filtration`.
/-- For a finite measure, a real-valued martingale is a martingale with
respect to its own natural filtration. -/
public theorem martingale_natural_filtration (hX : Martingale X ℱ μ) :
    Martingale X
      (Filtration.natural X (fun i ↦ (hX.stronglyAdapted i).mono (ℱ.le i))) μ := by
  let hXm : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX.stronglyAdapted i).mono (ℱ.le i)
  have hnat : Filtration.natural X hXm ≤ ℱ :=
    (_root_.adapted_iff_natural_le hXm).mp hX.stronglyAdapted.adapted
  refine martingale_of_le_filtration
    hnat hX (Filtration.stronglyAdapted_natural hXm).adapted

-- Proof sketch: use the containment of the natural filtration in `ℱ` coming from the
-- strong measurability of the submartingale via `adapted_iff_natural_le`, then apply
-- `submartingale_of_le_filtration`.
/-- For a finite measure, a real-valued submartingale is a submartingale with
respect to its own natural filtration. -/
public theorem submartingale_natural_filtration (hX : Submartingale X ℱ μ) :
    Submartingale X
      (Filtration.natural X (fun i ↦ (hX.stronglyAdapted i).mono (ℱ.le i))) μ := by
  let hXm : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX.stronglyAdapted i).mono (ℱ.le i)
  have hnat : Filtration.natural X hXm ≤ ℱ :=
    (_root_.adapted_iff_natural_le hXm).mp hX.stronglyAdapted.adapted
  refine submartingale_of_le_filtration
    hnat hX (Filtration.stronglyAdapted_natural hXm).adapted

-- Proof sketch: the natural filtration is smaller than `ℱ` by `adapted_iff_natural_le`, and the
-- supermartingale statement then follows from `supermartingale_of_le_filtration`.
/-- For a finite measure, a real-valued supermartingale is a supermartingale with
respect to its own natural filtration. -/
public theorem supermartingale_natural_filtration (hX : Supermartingale X ℱ μ) :
    Supermartingale X
      (Filtration.natural X (fun i ↦ (hX.stronglyAdapted i).mono (ℱ.le i))) μ := by
  let hXm : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX.stronglyAdapted i).mono (ℱ.le i)
  have hnat : Filtration.natural X hXm ≤ ℱ :=
    (_root_.adapted_iff_natural_le hXm).mp hX.stronglyAdapted.adapted
  refine supermartingale_of_le_filtration
    hnat hX (Filtration.stronglyAdapted_natural hXm).adapted

end

/-- A real-valued backward martingale on a finite measure space is uniformly integrable in
`L¹`. Each stage almost everywhere equals the conditional expectation of the time-zero
variable given the filtration at that stage. -/
public theorem Martingale.uniformIntegrable_backward {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration (OrderDual ℕ) mΩ} {X : OrderDual ℕ → Ω → ℝ}
    [IsFiniteMeasure μ] (hX : Martingale X ℱ μ) : UniformIntegrable X 1 μ := by
  have hUI : UniformIntegrable (fun n : OrderDual ℕ ↦ μ[X 0 | ℱ n]) 1 μ :=
    (hX.integrable 0).uniformIntegrable_condExp_filtration (f := ℱ)
  exact hUI.ae_eq fun n ↦
    hX.condExp_ae_eq (show n ≤ (0 : OrderDual ℕ) from Nat.zero_le (OrderDual.ofDual n))

end MeasureTheory
