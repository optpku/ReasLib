/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.DualBlockProximalGradient
public import ReasLib.Optimization.Duality.LinearComposite
import ReasLib.Analysis.Convex.Conjugate.Proper
import ReasLib.Analysis.Convex.Conjugate.Smooth
import ReasLib.Analysis.Convex.IntrinsicInterior
import ReasLib.Analysis.Convex.StrongConvexity.Minimizer
import ReasLib.Data.EReal.Supremum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of a two-block proximal-gradient dual

For the objective `f + g₁ + g₂`, absorb the first block into the strongly
convex term `f + g₁`. The reduced dual objective at a fixed second block is
the supremum of the original dual objective over the first block. The
reduction preserves the optimal dual value and sends an optimal block pair
to an optimal second block. A reduced primal maximizer at that block
minimizes the original composite objective.
-/

universe u

noncomputable section

open scoped BigOperators

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (σ : PosReal) (f g1 g2 : E → EReal)

namespace IsDualBlockProximalGradientProblem

/-- The reduced primal term `F = f + g₁` is finite exactly where both
`f` and `g₁` are finite. -/
private lemma reducedEffectiveDomain_eq
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    effective_domain (f + g1) = effective_domain f ∩ effective_domain g1 := by
  exact effective_domain_add_eq_inter h_problem.ne_bot (h_problem.g_proper 0).ne_bot

/-- The qualification witness for `f` and `g₁` already lies in
`ri (dom F)`. -/
private lemma mem_intrinsicInterior_reducedEffectiveDomain
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    {x : E}
    (hx_f : x ∈ intrinsicInterior ℝ (effective_domain f))
    (hx_g1 : x ∈ intrinsicInterior ℝ (effective_domain g1)) :
    x ∈ intrinsicInterior ℝ (effective_domain (f + g1)) := by
  -- First combine the two intrinsic-interior witnesses, then rewrite the reduced effective domain.
  rw [reducedEffectiveDomain_eq (σ := σ) (f := f) (g1 := g1) (g2 := g2) h_problem]
  exact _root_.mem_intrinsicInterior_inter hx_f hx_g1

/-- Adding the convex perturbation `g₁` preserves the `σ`-strong
convexity of `f`. -/
private lemma reducedStronglyConvex
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    StrongConvexOn (effective_domain (f + g1)) (σ : ℝ) (fun x ↦ ((f + g1) x).toReal) := by
  have hf_strong : is_strongly_convex_function f (σ : ℝ) := by
    -- Combine the modulus, the no-bottom property, and strong convexity on the effective domain.
    refine (is_strongly_convex_function_iff_strongConvexOn_toReal).2 ?_
    exact ⟨σ.2, h_problem.ne_bot, h_problem.f_strongly_convex⟩
  have hg1_convex : is_convex_function g1 := by
    simpa using h_problem.g_convex 0
  have hF_strong : is_strongly_convex_function (f + g1) (σ : ℝ) := by
    -- The reduced sum inherits the same modulus because `g₁` is convex.
    simpa [Pi.add_apply] using!
      is_strongly_convex_function_add_of_is_convex_function
        hf_strong
        hg1_convex
        (fun x ↦ (h_problem.g_proper 0).ne_bot x)
  exact strongConvexOn_toReal_of_is_strongly_convex_function hF_strong

/-- For a two-block proximal-gradient problem with modulus `σ`, the reduced problem
with primal term `f + g₁`, nonsmooth term `g₂`, and identity map satisfies the
dual-based proximal-gradient assumptions with the same modulus. -/
public theorem toReducedProblem
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    IsDualBasedProximalGradientProblem (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) σ := by
  -- Inherit the second-block properties and verify the assumptions for the reduced sum.
  refine
    { toIsProperExtendedRealFunction := ?_
      f_closed := ?_
      f_strongly_convex := reducedStronglyConvex (σ := σ) (f := f) (g1 := g1) (g2 := g2) h_problem
      g_proper := h_problem.g_proper 1
      g_closed := h_problem.g_closed 1
      g_convex := h_problem.g_convex 1
      qualification := ?_ }
  · refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · intro x
      -- Neither summand of `F = f + g₁` can take the value `⊥`.
      simpa [Pi.add_apply, EReal.add_ne_bot_iff] using
        And.intro (h_problem.ne_bot x) ((h_problem.g_proper 0).ne_bot x)
    · rcases IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior h_problem with
        ⟨xHat, hxHat_f, hxHat_g⟩
      refine ⟨xHat, ?_⟩
      exact
        intrinsicInterior_subset <|
          mem_intrinsicInterior_reducedEffectiveDomain
            (σ := σ)
            (f := f)
            (g1 := g1)
            (g2 := g2)
            h_problem
            hxHat_f
            (hxHat_g 0)
  · -- Lower semicontinuity is preserved under `EReal` addition once both summands avoid `⊥`.
    simpa [Pi.add_apply] using!
      h_problem.f_closed.add'
        (h_problem.g_closed 0)
        (fun x ↦ EReal.continuousAt_add
          (Or.inr ((h_problem.g_proper 0).ne_bot x))
          (Or.inl (h_problem.ne_bot x)))
  · rcases IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior h_problem with
      ⟨xHat, hxHat_f, hxHat_g⟩
    refine ⟨xHat, ?_⟩
    constructor
    · exact
        mem_intrinsicInterior_reducedEffectiveDomain
          (σ := σ)
          (f := f)
          (g1 := g1)
          (g2 := g2)
          h_problem
          hxHat_f
          (hxHat_g 0)
    · -- The second block witness is already a witness for the identity-map qualification.
      change xHat ∈ intrinsicInterior ℝ (effective_domain g2)
      simpa using hxHat_g 1

end IsDualBlockProximalGradientProblem

/-- Conjugating the primal conjugate `h∗` at `toDualMap x` matches the
usual biconjugate evaluation of `h` at `x`. -/
private lemma conjugatePrimalDual_eq_biconjugateEval
    (h : E → EReal) (x : E) :
    conjugate_function (conjugate_function_primal h) (InnerProductSpace.toDualMap ℝ E x) =
      conjugate_function (conjugate_function h) (Module.Dual.eval ℝ E x) := by
  -- Rewrite both conjugates as suprema and compare their ranges through the Riesz surjection.
  rw [conjugate_function_apply, conjugate_function_apply]
  have hrange :
      Set.range (fun z : E ↦ (((InnerProductSpace.toDualMap ℝ E x) z : ℝ) : EReal) - conjugate_function_primal h z) =
        Set.range (fun y : Module.Dual ℝ E ↦ ((y x : ℝ) : EReal) - conjugate_function h y) := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨InnerProductSpace.toDualMap ℝ E z, ?_⟩
      -- On primal points, the two affine-minus-conjugate integrands are the same pairing.
      dsimp
      simpa [real_inner_comm]
    · rintro ⟨y, rfl⟩
      let yc : StrongDual ℝ E := LinearMap.toContinuousLinearMap y
      rcases (InnerProductSpace.toDual ℝ E).surjective yc with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hy : y = InnerProductSpace.toDualMap ℝ E z := by
        ext w
        have hw := congrArg (fun ψ : StrongDual ℝ E ↦ ψ w) hz.symm
        simpa [yc, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hw
      -- Re-express the arbitrary dual vector through its primal representative.
      dsimp
      simpa [hy, InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
  simpa using congrArg sSup hrange

/-- A proper closed convex function is recovered by conjugating its
primal conjugate and evaluating at `toDualMap x`. -/
private lemma conjugatePrimalDual_eq_self
    (h : E → EReal)
    (hh_proper : IsProperExtendedRealFunction h)
    (hh_closed : LowerSemicontinuous h)
    (hh_convex : is_convex_function h)
    (x : E) :
    conjugate_function (conjugate_function_primal h) (InnerProductSpace.toDualMap ℝ E x) = h x := by
  -- First identify the primal-conjugate conjugate with the standard biconjugate spelling.
  calc
    conjugate_function (conjugate_function_primal h) (InnerProductSpace.toDualMap ℝ E x) =
        conjugate_function (conjugate_function h) (Module.Dual.eval ℝ E x) :=
      conjugatePrimalDual_eq_biconjugateEval (h := h) x
    _ = h x := by
      -- Then use the closed/proper/convex owner theorem to collapse the biconjugate.
      simpa [biconjugate_function] using
        congrArg (fun g : E → EReal ↦ g x)
          (biconjugate_function_eq_self_of_proper_closed_convex
            h hh_proper hh_closed hh_convex)

/-- The conjugate of the sum of the biconjugates, evaluated at `y`, is the
reduced conjugate `(f + g₁)∗ y`. -/
private lemma conjugateSumOfPrimalConjugates_eq_reducedConjugate
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    conjugate_function (conjugate_function (conjugate_function_primal f) + conjugate_function (conjugate_function_primal g1))
        (Module.Dual.eval ℝ E y) =
      conjugate_function_primal (f + g1) y := by
  have hf_convex : is_convex_function f := by
    have hf_convex_toReal :
        ConvexOn ℝ (effective_domain f) (fun z : E ↦ (f z).toReal) := by
      -- The standing strong-convexity owner already contains the convexity of `f`.
      exact (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
    rw [is_convex_function_iff_convexOn_toReal (fun z _ ↦ h_problem.ne_bot z)]
    exact hf_convex_toReal
  have hf_star_biconj : ∀ x : E,
      conjugate_function (conjugate_function_primal f) (InnerProductSpace.toDualMap ℝ E x) = f x :=
    conjugatePrimalDual_eq_self
      (h := f)
      h_problem.toIsProperExtendedRealFunction
      h_problem.f_closed
      hf_convex
  have hg1_star_biconj : ∀ x : E,
      conjugate_function (conjugate_function_primal g1) (InnerProductSpace.toDualMap ℝ E x) = g1 x :=
    conjugatePrimalDual_eq_self
      (h := g1)
      (h_problem.g_proper 0)
      (h_problem.g_closed 0)
      (h_problem.g_convex 0)
  have hrange :
      Set.range
        (fun φ : Module.Dual ℝ E ↦
          (((Module.Dual.eval ℝ E y) φ : ℝ) : EReal) -
            (conjugate_function (conjugate_function_primal f) φ + conjugate_function (conjugate_function_primal g1) φ)) =
        Set.range (fun x : E ↦ (((inner ℝ x y : ℝ) : EReal)) - (f + g1) x) := by
    ext r
    constructor
    · rintro ⟨φ, rfl⟩
      let φc : StrongDual ℝ E := LinearMap.toContinuousLinearMap φ
      rcases (InnerProductSpace.toDual ℝ E).surjective φc with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have hφ : φ = InnerProductSpace.toDualMap ℝ E x := by
        ext w
        have hw := congrArg (fun ψ : StrongDual ℝ E ↦ ψ w) hx.symm
        simpa [φc, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hw
      -- Replace the dual vector by its primal representative and collapse both biconjugates.
      dsimp
      simpa [hφ, hf_star_biconj x, hg1_star_biconj x, Pi.add_apply,
        InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
    · rintro ⟨x, rfl⟩
      refine ⟨InnerProductSpace.toDualMap ℝ E x, ?_⟩
      -- The forward Riesz image gives the matching dual integrand immediately.
      dsimp
      simpa [hf_star_biconj x, hg1_star_biconj x, Pi.add_apply,
        InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
  -- Compare the two conjugate supremums through the same range identification.
  rw [conjugate_function_apply, conjugate_function_primal_apply, conjugate_function_apply]
  simpa [Pi.add_apply, InnerProductSpace.toDualMap_apply_apply,
    real_inner_comm] using congrArg sSup hrange

/-- Strong convexity of the reduced primal term `F = f + g₁` makes its
conjugate finite at every dual point. -/
private lemma reducedConjugateFinite
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    conjugate_function_primal (f + g1) y ≠ ⊥ ∧ conjugate_function_primal (f + g1) y < ⊤ := by
  have hRed :=
    IsDualBlockProximalGradientProblem.toReducedProblem
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
  -- The reduced problem provides properness, lower semicontinuity, and strong convexity.
  have hfin :=
    conjugate_function_finite_of_proper_closed_strongConvexOn
      (σ : ℝ)
      σ.2
      (f + g1)
      hRed.toIsProperExtendedRealFunction
      hRed.f_closed
      hRed.f_strongly_convex
      (InnerProductSpace.toDual ℝ E y)
  simpa [conjugate_function_strongDual, conjugate_function_primal_apply, conjugate_function] using
    hfin

/-- Every first-block slice majorizes the reduced conjugate
`(f + g₁)∗`. -/
private lemma reducedConjugate_le_firstBlockSlice
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y z : E) :
    conjugate_function_primal (f + g1) y ≤ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z) := by
  have hf_conj_ne_bot : conjugate_function_primal f (z + y) ≠ ⊥ := by
    -- Properness keeps every conjugate evaluation away from `⊥`.
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        f
        h_problem.toIsProperExtendedRealFunction
        (InnerProductSpace.toDualMap ℝ E (z + y))
  have hg1_conj_ne_bot : conjugate_function_primal g1 (-z) ≠ ⊥ := by
    -- Properness of the first block excludes bottom for its conjugate.
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        g1
        (h_problem.g_proper 0)
        (InnerProductSpace.toDualMap ℝ E (-z))
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  refine sSup_le ?_
  rintro _ ⟨x, rfl⟩
  have hf :
      (((inner ℝ x z : ℝ) : EReal)) + (((inner ℝ x y : ℝ) : EReal)) ≤
        f x + conjugate_function_primal f (z + y) := by
    simpa [conjugate_function_primal_apply, InnerProductSpace.toDualMap_apply_apply,
      real_inner_comm, inner_add_right, EReal.coe_add] using
      fenchel_inequality
        f
        x
        (InnerProductSpace.toDualMap ℝ E (z + y))
        h_problem.toIsProperExtendedRealFunction
  have hg :
      (((inner ℝ x (-z) : ℝ) : EReal)) ≤
        g1 x + conjugate_function_primal g1 (-z) := by
    simpa [conjugate_function_primal_apply, InnerProductSpace.toDualMap_apply_apply,
      real_inner_comm] using
      fenchel_inequality
        g1
        x
        (InnerProductSpace.toDualMap ℝ E (-z))
        (h_problem.g_proper 0)
  have hpair :
      ((((inner ℝ x z : ℝ) : EReal)) + (((inner ℝ x y : ℝ) : EReal))) +
          (((inner ℝ x (-z) : ℝ) : EReal)) =
        (((inner ℝ x y : ℝ) : EReal)) := by
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    rw [inner_neg_right]
    ring
  have hsum :
      (((inner ℝ x y : ℝ) : EReal)) ≤
        (f + g1) x + (conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) := by
    calc
      (((inner ℝ x y : ℝ) : EReal)) =
          ((((inner ℝ x z : ℝ) : EReal)) + (((inner ℝ x y : ℝ) : EReal))) +
            (((inner ℝ x (-z) : ℝ) : EReal)) := by
              symm
              exact hpair
      _ ≤ (f x + conjugate_function_primal f (z + y)) + (g1 x + conjugate_function_primal g1 (-z)) := add_le_add hf hg
      _ = (f + g1) x + (conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) := by
            simp [add_assoc, add_left_comm, add_comm]
  have hFx_ne_bot : (f + g1) x ≠ ⊥ := by
    simpa [Pi.add_apply, EReal.add_ne_bot_iff] using
      And.intro (h_problem.ne_bot x) ((h_problem.g_proper 0).ne_bot x)
  have hrhs_ne_bot :
      conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z) ≠ ⊥ := by
    simpa using (EReal.add_ne_bot_iff.mpr ⟨hf_conj_ne_bot, hg1_conj_ne_bot⟩)
  have hsub :
      ((((InnerProductSpace.toDualMap ℝ E y) x : ℝ) : EReal) - (f + g1) x) ≤
        conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z) := by
    have hsum' :
        (((inner ℝ y x : ℝ) : EReal)) ≤
          (f + g1) x + (conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) := by
      simpa [real_inner_comm] using hsum
    exact
      (EReal.sub_le_iff_le_add
        (a := ((((InnerProductSpace.toDualMap ℝ E y) x : ℝ) : EReal)))
        (b := (f + g1) x)
        (c := conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z))
        (.inl hFx_ne_bot)
        (.inr hrhs_ne_bot)).2 (by
          simpa [InnerProductSpace.toDualMap_apply_apply, add_assoc, add_left_comm, add_comm] using
            hsum')
  simpa [InnerProductSpace.toDualMap_apply_apply] using hsub

/-- The first-block slice parameterization is the infimal convolution
`(f∗) □ (g₁∗)` after the change of variables `u = z + y`. -/
private lemma firstBlockSlice_sInf_eq_infimalConvolution
    (y : E) :
    sInf (Set.range fun z : E ↦
      conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) =
      infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1) y := by
  have hrange :
      Set.range (fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) =
        Set.range (fun u : E ↦ conjugate_function_primal f u + conjugate_function_primal g1 (y - u)) := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨z + y, ?_⟩
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    · rintro ⟨u, rfl⟩
      refine ⟨u - y, ?_⟩
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Rewrite the `iInf` owner of `□` into the equivalent `sInf` over the translated slice range.
  calc
    sInf (Set.range fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z))
        = sInf (Set.range fun u : E ↦ conjugate_function_primal f u + conjugate_function_primal g1 (y - u)) := by
            rw [hrange]
    _ = infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1) y := by
          rw [sInf_range]
          exact (infimal_convolution_apply (conjugate_function_primal f)
            (conjugate_function_primal g1) y).symm

/-- The infimal convolution `(f∗) □ (g₁∗)` is finite everywhere. -/
private lemma firstBlockDualInfimalConvolution_realValued
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    ∀ y : E, ∃ r : ℝ, ((infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1)) y) = (r : EReal) := by
  intro y
  have hf_strong : is_strongly_convex_function f (σ : ℝ) := by
    -- Assemble the strong-convexity predicate for the first extended-real function.
    refine (is_strongly_convex_function_iff_strongConvexOn_toReal).2 ?_
    exact ⟨σ.2, h_problem.ne_bot, h_problem.f_strongly_convex⟩
  have hf_conj_finite :
      ∀ v : E, conjugate_function_primal f v ≠ ⊥ ∧ conjugate_function_primal f v < ⊤ := by
    intro v
    have hfin :=
      conjugate_function_finite_of_proper_closed_strongConvexOn
        (σ : ℝ)
        σ.2
        f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
        (InnerProductSpace.toDual ℝ E v)
    simpa [conjugate_function_strongDual, conjugate_function_primal_apply, conjugate_function] using
      hfin
  have hg1_convex : is_convex_function g1 := h_problem.g_convex 0
  rcases
      conjugate_function_effective_domain_nonempty
        g1
        (h_problem.g_proper 0)
        hg1_convex with
    ⟨v0Dual, hv0Dual_dom⟩
  let v0Strong : StrongDual ℝ E := LinearMap.toContinuousLinearMap v0Dual
  rcases
      (InnerProductSpace.toDual ℝ E).surjective
        v0Strong with
    ⟨v0, hv0⟩
  have hv0_top : conjugate_function_primal g1 v0 ≠ ⊤ := by
    have hv0Strong_top : conjugate_function g1 v0Strong < ⊤ := by
      simpa [v0Strong] using mem_effective_domain.mp hv0Dual_dom
    have hv0_top' : conjugate_function g1 (InnerProductSpace.toDualMap ℝ E v0) < ⊤ := by
      simpa [v0Strong, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hv0 ▸ hv0Strong_top
    rw [conjugate_function_primal_apply]
    exact ne_of_lt hv0_top'
  have hv0_bot : conjugate_function_primal g1 v0 ≠ ⊥ := by
    have hv0Strong_bot : conjugate_function g1 v0Strong ≠ ⊥ := by
      simpa [v0Strong] using
        conjugate_function_ne_bot_of_proper g1 (h_problem.g_proper 0) v0Dual
    have hv0_bot' : conjugate_function g1 (InnerProductSpace.toDualMap ℝ E v0) ≠ ⊥ := by
      simpa [v0Strong, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hv0 ▸ hv0Strong_bot
    rw [conjugate_function_primal_apply]
    exact hv0_bot'
  let S : Set EReal := Set.range fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)
  have hS_lt_top : sInf S < ⊤ := by
    refine lt_of_le_of_lt (sInf_le (show conjugate_function_primal f (-v0 + y) + conjugate_function_primal g1 (-(-v0)) ∈ S by
      exact ⟨-v0, rfl⟩)) ?_
    simpa [S, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      EReal.add_lt_top (ne_of_lt (hf_conj_finite (y - v0)).2) hv0_top
  have hred_fin := reducedConjugateFinite (σ := σ) (f := f) (g1 := g1) (g2 := g2) h_problem y
  have hred_le : conjugate_function_primal (f + g1) y ≤ sInf S := by
    refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    exact reducedConjugate_le_firstBlockSlice (σ := σ) (f := f) (g1 := g1) (g2 := g2) h_problem y z
  have hS_ne_bot : sInf S ≠ ⊥ := by
    intro hS_bot
    have : conjugate_function_primal (f + g1) y = ⊥ := le_antisymm (by simpa [hS_bot] using hred_le) bot_le
    exact hred_fin.1 this
  have hinf_ne_bot : (infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1)) y ≠ ⊥ := by
    rw [← firstBlockSlice_sInf_eq_infimalConvolution (f := f) (g1 := g1) y]
    exact hS_ne_bot
  have hinf_lt_top : (infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1)) y < ⊤ := by
    rw [← firstBlockSlice_sInf_eq_infimalConvolution (f := f) (g1 := g1) y]
    exact hS_lt_top
  -- Once both infinite values are excluded, the infimal convolution is an `EReal` coercion.
  refine ⟨((infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1)) y).toReal, ?_⟩
  simpa using (EReal.coe_toReal (ne_of_lt hinf_lt_top) hinf_ne_bot).symm

/-- The reduced conjugate `(f + g₁)∗` is the first-block infimal
convolution slice of `f∗` and `g₁∗`. -/
private lemma reducedConjugate_eq_infimalConvolutionFirstBlock
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    conjugate_function_primal (f + g1) y = sInf (Set.range fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) := by
  have hf_convex : is_convex_function f := by
    have hf_convex_toReal :
        ConvexOn ℝ (effective_domain f) (fun z : E ↦ (f z).toReal) := by
      -- Strong convexity implies the convexity needed for primal-conjugate properness.
      exact (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
    rw [is_convex_function_iff_convexOn_toReal (fun z _ ↦ h_problem.ne_bot z)]
    exact hf_convex_toReal
  have hf_star_proper : IsProperExtendedRealFunction (conjugate_function_primal f) :=
    conjugate_function_primal_proper_of_proper_convex
      f
      h_problem.toIsProperExtendedRealFunction
      hf_convex
  have hg1_star_proper : IsProperExtendedRealFunction (conjugate_function_primal g1) :=
    conjugate_function_primal_proper_of_proper_convex
      g1
      (h_problem.g_proper 0)
      (h_problem.g_convex 0)
  -- Use the Riesz pairing to express the conjugate of the sum of the biconjugates.
  calc
    conjugate_function_primal (f + g1) y =
        conjugate_function (conjugate_function (conjugate_function_primal f) + conjugate_function (conjugate_function_primal g1))
          (Module.Dual.eval ℝ E y) := by
            symm
            exact
              conjugateSumOfPrimalConjugates_eq_reducedConjugate
                (σ := σ)
                (f := f)
                (g1 := g1)
                (g2 := g2)
                h_problem
                y
    _ = (infimal_convolution (conjugate_function_primal f) (conjugate_function_primal g1)) y := by
          symm
          exact
            infimal_convolution.eq_conjugate_sum_apply
              (conjugate_function_primal f)
              (conjugate_function_primal g1)
              hf_star_proper
              hg1_star_proper
              (conjugate_function_closed_and_convex f).1
              (conjugate_function_closed_and_convex g1).1
              (conjugate_function_closed_and_convex f).2
              (conjugate_function_closed_and_convex g1).2
              (firstBlockDualInfimalConvolution_realValued
                (σ := σ)
                (f := f)
                (g1 := g1)
                (g2 := g2)
                h_problem)
              y
    _ = sInf (Set.range fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) := by
          rw [← firstBlockSlice_sInf_eq_infimalConvolution (f := f) (g1 := g1) y]

/-- Fixing the second block, the two-block dual objective is bounded
above by the reduced dual objective at that second component. -/
private lemma blockDualObjective_le_reducedDualObjectiveSecond
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : Fin 2 → E) :
    q(f, ![g1, g2]) y ≤ (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) (y 1) := by
  have hf_conj_ne_bot : conjugate_function_primal f (y 0 + y 1) ≠ ⊥ := by
    -- Properness keeps every conjugate evaluation finite below.
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        f
        h_problem.toIsProperExtendedRealFunction
        (InnerProductSpace.toDualMap ℝ E (y 0 + y 1))
  have hg1_conj_ne_bot : conjugate_function_primal g1 (-y 0) ≠ ⊥ := by
    -- The same owner theorem applies to the first block penalty.
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        g1
        (h_problem.g_proper 0)
        (InnerProductSpace.toDualMap ℝ E (-y 0))
  have hg2_conj_ne_bot : conjugate_function_primal g2 (-y 1) ≠ ⊥ := by
    -- The second block conjugate stays away from `⊥` as well.
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        g2
        (h_problem.g_proper 1)
        (InnerProductSpace.toDualMap ℝ E (-y 1))
  have hconj_le :
      conjugate_function_primal (f + g1) (y 1) ≤ conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0) := by
    -- Route correction: bound the reduced conjugate directly by Fenchel on `f` and `g₁`,
    -- instead of importing the broken duplicated-model bridge.
    rw [conjugate_function_primal_apply, conjugate_function_apply]
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    have hf :
        (((inner ℝ x (y 0) : ℝ) : EReal)) +
            (((inner ℝ x (y 1) : ℝ) : EReal)) ≤
          f x + conjugate_function_primal f (y 0 + y 1) := by
      simpa [conjugate_function_primal_apply, InnerProductSpace.toDualMap_apply_apply,
        real_inner_comm, inner_add_right, EReal.coe_add] using
        fenchel_inequality
          f
          x
          (InnerProductSpace.toDualMap ℝ E (y 0 + y 1))
          h_problem.toIsProperExtendedRealFunction
    have hg :
        (((inner ℝ x (-y 0) : ℝ) : EReal)) ≤
          g1 x + conjugate_function_primal g1 (-y 0) := by
      simpa [conjugate_function_primal_apply, InnerProductSpace.toDualMap_apply_apply,
        real_inner_comm] using
        fenchel_inequality
          g1
          x
          (InnerProductSpace.toDualMap ℝ E (-y 0))
          (h_problem.g_proper 0)
    have hpair :
        ((((inner ℝ x (y 0) : ℝ) : EReal)) +
            (((inner ℝ x (y 1) : ℝ) : EReal))) +
            (((inner ℝ x (-y 0) : ℝ) : EReal)) =
          (((inner ℝ x (y 1) : ℝ) : EReal)) := by
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      rw [inner_neg_right]
      ring
    have hsum :
        (((inner ℝ x (y 1) : ℝ) : EReal)) ≤
          (f + g1) x + (conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0)) := by
      calc
        (((inner ℝ x (y 1) : ℝ) : EReal)) =
            ((((inner ℝ x (y 0) : ℝ) : EReal)) +
              (((inner ℝ x (y 1) : ℝ) : EReal))) +
              (((inner ℝ x (-y 0) : ℝ) : EReal)) := by
                symm
                exact hpair
        _ ≤ (f x + conjugate_function_primal f (y 0 + y 1)) + (g1 x + conjugate_function_primal g1 (-y 0)) := add_le_add hf hg
        _ = (f + g1) x + (conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0)) := by
              simp [add_assoc, add_left_comm, add_comm]
    have hFx_ne_bot : (f + g1) x ≠ ⊥ := by
      simpa [Pi.add_apply, EReal.add_ne_bot_iff] using
        And.intro (h_problem.ne_bot x) ((h_problem.g_proper 0).ne_bot x)
    have hrhs_ne_bot :
        conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0) ≠ ⊥ := by
      simpa using (EReal.add_ne_bot_iff.mpr ⟨hf_conj_ne_bot, hg1_conj_ne_bot⟩)
    have hsub :
        ((((InnerProductSpace.toDualMap ℝ E (y 1)) x : ℝ) : EReal) - (f + g1) x) ≤
          conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0) := by
      have hsum' :
          (((inner ℝ (y 1) x : ℝ) : EReal)) ≤
            (f + g1) x + (conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0)) := by
        simpa [real_inner_comm] using hsum
      exact
        (EReal.sub_le_iff_le_add
          (a := ((((InnerProductSpace.toDualMap ℝ E (y 1)) x : ℝ) : EReal)))
          (b := (f + g1) x)
          (c := conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0))
          (.inl hFx_ne_bot)
          (.inr hrhs_ne_bot)).2 (by
            simpa [InnerProductSpace.toDualMap_apply_apply, add_assoc, add_left_comm, add_comm] using
              hsum')
    simpa [InnerProductSpace.toDualMap_apply_apply] using hsub
  have hmain :
      -(conjugate_function_primal f (y 0 + y 1)) - conjugate_function_primal g1 (-y 0) ≤ -(conjugate_function_primal (f + g1) (y 1)) := by
    -- Collapse the two conjugate terms into one negated sum, then reverse the order.
    calc
      -(conjugate_function_primal f (y 0 + y 1)) - conjugate_function_primal g1 (-y 0) =
          -(conjugate_function_primal f (y 0 + y 1) + conjugate_function_primal g1 (-y 0)) := by
            simpa using
              (EReal.neg_add
                (.inl hf_conj_ne_bot)
                (.inr hg1_conj_ne_bot)).symm
      _ ≤ -(conjugate_function_primal (f + g1) (y 1)) := by
            simpa using (EReal.neg_le_neg_iff.mpr hconj_le)
  -- Rewrite both dual objectives and add the common `g₂` term on the right.
  rw [dual_block_proximal_gradient_dual_objective_apply,
    dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, Fin.sum_univ_two]
  have hsum_blocks :
      ∑ i, conjugate_function_primal (![g1, g2] i) (-y i) = conjugate_function_primal g1 (-y 0) + conjugate_function_primal g2 (-y 1) := by
    simp
  have hsum_conj :
      -((conjugate_function_primal g1 (-y 0)) + (conjugate_function_primal g2 (-y 1))) =
        -(conjugate_function_primal g1 (-y 0)) - conjugate_function_primal g2 (-y 1) := by
    simpa using
      (EReal.neg_add
        (.inl hg1_conj_ne_bot)
        (.inr hg2_conj_ne_bot))
  rw [hsum_blocks]
  have hleft :
      -(conjugate_function_primal f (y 0 + y 1)) - (conjugate_function_primal g1 (-y 0) + conjugate_function_primal g2 (-y 1)) =
        (-(conjugate_function_primal f (y 0 + y 1)) - conjugate_function_primal g1 (-y 0)) - conjugate_function_primal g2 (-y 1) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      congrArg (fun t : EReal ↦ -(conjugate_function_primal f (y 0 + y 1)) + t) hsum_conj
  rw [hleft, LinearMap.adjoint_id]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    add_le_add_right hmain (-(conjugate_function_primal g2 (-y 1)))

/-- On the literal two-block slice `![z, y]`, the block dual objective
expands to the stable first/second-block normal form used in the reduced dual bridge. -/
private lemma blockDualObjective_firstSecondSlice_apply
    (z y : E) :
    q(f, ![g1, g2]) ![z, y] =
      -(conjugate_function_primal f (z + y)) - (conjugate_function_primal g1 (-z) + conjugate_function_primal g2 (-y)) := by
  -- Normalize the two-block vector literal once so later slice proofs can stay in this spelling.
  rw [dual_block_proximal_gradient_dual_objective_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- For fixed `y`, the reduced dual objective is the supremum of the
two-block dual objective over all first-block slices `z ↦ (z, y)`. -/
private lemma reducedDualObjective_eq_sSup_blockFirstSlice
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y = sSup (Set.range fun z : E ↦ q(f, ![g1, g2]) ![z, y]) := by
  have hg2_conj_ne_bot : conjugate_function_primal g2 (-y) ≠ ⊥ := by
    -- Properness of `g₂` keeps its conjugate away from `⊥` at the current second-block slice.
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        g2
        (h_problem.g_proper 1)
        (InnerProductSpace.toDualMap ℝ E (-y))
  by_cases htop : conjugate_function_primal g2 (-y) = ⊤
  · -- If `g₂*(-y) = ⊤`, then both the reduced dual objective and every block slice collapse to `⊥`.
    rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, htop]
    have hsliceTop :
        (fun z : E ↦ q(f, ![g1, g2]) ![z, y]) =
          fun _ : E ↦ (⊥ : EReal) := by
      funext z
      have hg1_conj_ne_bot : conjugate_function_primal g1 (-z) ≠ ⊥ := by
        -- The first-block conjugate is proper at every slice point.
        simpa [conjugate_function_primal_apply] using
          conjugate_function_ne_bot_of_proper
            g1
            (h_problem.g_proper 0)
            (InnerProductSpace.toDualMap ℝ E (-z))
      have hsum_top : conjugate_function_primal g1 (-z) + ⊤ = ⊤ := by
        simpa using EReal.add_top_of_ne_bot hg1_conj_ne_bot
      have hsum_top' :
          conjugate_function g1 (InnerProductSpace.toDualMap ℝ E (-z)) + ⊤ = ⊤ := by
        simpa [conjugate_function_primal_apply] using hsum_top
      rw [blockDualObjective_firstSecondSlice_apply (f := f) (g1 := g1) (g2 := g2) z y, htop]
      rw [hsum_top']
      simp [sub_eq_add_neg]
    rw [hsliceTop]
    simp
  · let r : ℝ := (conjugate_function_primal g2 (-y)).toReal
    have hg2_val : ((r : ℝ) : EReal) = conjugate_function_primal g2 (-y) := by
      -- On the finite branch, recover the second conjugate value from its real part.
      exact EReal.coe_toReal htop hg2_conj_ne_bot
    have hred_fin :=
      reducedConjugateFinite
        (σ := σ)
        (f := f)
        (g1 := g1)
        (g2 := g2)
        h_problem
        y
    have hsInf_eq :
        conjugate_function_primal (f + g1) y = sInf (Set.range fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) :=
      reducedConjugate_eq_infimalConvolutionFirstBlock
        (σ := σ)
        (f := f)
        (g1 := g1)
        (g2 := g2)
        h_problem
        y
    let posSlice : E → EReal := fun z ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z) + ((r : ℝ) : EReal)
    let negSlice : E → EReal := fun z ↦ -(posSlice z)
    have hnegIntegrandRange :
        Set.range negSlice = -Set.range posSlice := by
      -- The normalized slice family is exactly the pointwise negation of the positive slice
      -- range.
      ext t
      constructor
      · rintro ⟨z, rfl⟩
        rw [Set.mem_neg]
        exact ⟨z, by simp [negSlice, posSlice]⟩
      · rw [Set.mem_neg]
        rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        simpa [negSlice, posSlice] using congrArg Neg.neg hz
    have hnegRange :
        -Set.range negSlice = Set.range posSlice := by
      -- Negating the normalized slice range removes the outer minus pointwise.
      calc
        -Set.range negSlice = -(-Set.range posSlice) := by
              rw [hnegIntegrandRange]
        _ = Set.range posSlice := by
              ext t
              simp [Set.mem_neg]
    have hsupSlices :
        sSup (Set.range negSlice) = -(sInf (Set.range posSlice)) := by
      -- Convert the supremum of the negated slice family into the negated infimum of the
      -- positive slice family through the standard `EReal` negation bridge.
      have hsInf_neg :
          sInf (Set.range posSlice) = -sSup (Set.range negSlice) := by
        calc
          sInf (Set.range posSlice) = sInf (-Set.range negSlice) := by
                  rw [hnegRange]
          _ = -sSup (Set.range negSlice) := by
                  exact ereal_sInf_neg (Set.range negSlice)
      calc
        sSup (Set.range negSlice) = -(-sSup (Set.range negSlice)) := by
          simp
        _ = -(sInf (Set.range posSlice)) := by
                rw [hsInf_neg]
    have hsliceFun :
        (fun z : E ↦ q(f, ![g1, g2]) ![z, y]) =
          negSlice := by
      -- Freeze the slice integrand in the finite branch using the recovered real scalar `r`.
      funext z
      have hf_conj_ne_bot : conjugate_function_primal f (z + y) ≠ ⊥ := by
        simpa [conjugate_function_primal_apply] using
          conjugate_function_ne_bot_of_proper
            f
            h_problem.toIsProperExtendedRealFunction
            (InnerProductSpace.toDualMap ℝ E (z + y))
      have hg1_conj_ne_bot : conjugate_function_primal g1 (-z) ≠ ⊥ := by
        simpa [conjugate_function_primal_apply] using
          conjugate_function_ne_bot_of_proper
            g1
            (h_problem.g_proper 0)
            (InnerProductSpace.toDualMap ℝ E (-z))
      have hsum_ne_bot :
          conjugate_function_primal g2 (-y) + conjugate_function_primal g1 (-z) ≠ ⊥ := by
        simpa [add_comm] using
          (EReal.add_ne_bot_iff.mpr ⟨hg2_conj_ne_bot, hg1_conj_ne_bot⟩)
      rw [blockDualObjective_firstSecondSlice_apply (f := f) (g1 := g1) (g2 := g2) z y]
      simpa [negSlice, posSlice, hg2_val, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (EReal.neg_add (.inl hf_conj_ne_bot) (.inr hsum_ne_bot)).symm
    -- Route correction: keep the reduced-owner slice proof entirely in the literal `![z, y]`
    -- normal form, and use `ereal_sInf_neg` only after the constant `(g₂∗)(-y)` is isolated.
    calc
      (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y = -(conjugate_function_primal (f + g1) y + ((r : ℝ) : EReal)) := by
        rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, ← hg2_val]
        simpa [sub_eq_add_neg] using
          (EReal.neg_add (.inl hred_fin.1) (.inr (EReal.coe_ne_bot r))).symm
      _ = -(sInf (Set.range fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z)) + ((r : ℝ) : EReal)) := by
        rw [hsInf_eq]
      _ = -(sInf
            (Set.range posSlice)) := by
        simpa [posSlice] using
          congrArg Neg.neg
            ((ReasLib.Optimization.Duality.ADMMStrongDuality.ereal_sInf_range_add_finite
              (φ := fun z : E ↦ conjugate_function_primal f (z + y) + conjugate_function_primal g1 (-z))
              (r := r)).symm)
      _ = sSup (Set.range negSlice) := by
        rw [hsupSlices]
      _ = sSup (Set.range fun z : E ↦ q(f, ![g1, g2]) ![z, y]) := by
        rw [hsliceFun]

/-- The reduced dual problem value is the supremum of the
reduced dual objective in primal coordinates. -/
private lemma reducedDualProblemValue_eq_sSup_primal :
    (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) = sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E))) := by
  -- Compare the canonical dual-owner supremum with the primal-space Riesz model pointwise.
  rw [dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro z ⟨φ, rfl⟩
    let φc : StrongDual ℝ E := LinearMap.toContinuousLinearMap φ
    rcases (InnerProductSpace.toDual ℝ E).surjective φc with ⟨y, hy⟩
    have hφ : φ = InnerProductSpace.toDualMap ℝ E y := by
      ext w
      have hw := congrArg (fun ψ : StrongDual ℝ E ↦ ψ w) hy.symm
      simpa [φc, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hw
    rw [hφ]
    have hobj :
        dual_based_proximal_gradient_lagrange_dual_objective (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)
            (InnerProductSpace.toDualMap ℝ E y) =
          (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y := by
      symm
      simpa using (primalDualObjective_eq_dualOwner (f := f + g1) (g := g2) (LinearMap.id : E →ₗ[ℝ] E) y).symm
    calc
      dual_based_proximal_gradient_lagrange_dual_objective (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)
          (InnerProductSpace.toDualMap ℝ E y) = (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y := hobj
      _ ≤ sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E))) := le_sSup ⟨y, rfl⟩
  · refine sSup_le ?_
    rintro z ⟨y, rfl⟩
    have hobj :
        (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y =
          dual_based_proximal_gradient_lagrange_dual_objective (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)
            (InnerProductSpace.toDualMap ℝ E y) := by
      simpa using primalDualObjective_eq_dualOwner (f := f + g1) (g := g2) (LinearMap.id : E →ₗ[ℝ] E) y
    calc
      (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y =
          dual_based_proximal_gradient_lagrange_dual_objective (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)
            (InnerProductSpace.toDualMap ℝ E y) := hobj
      _ ≤
          sSup
            (Set.range
              (dual_based_proximal_gradient_lagrange_dual_objective (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E))) :=
        le_sSup ⟨InnerProductSpace.toDualMap ℝ E y, rfl⟩

/-- The reduced and two-block dual problem values coincide once both
models are related through the same primal objective `f + g₁ + g₂`. -/
private lemma reducedDualProblemValue_eq_blockDualProblemValue
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) = q_opt(f, ![g1, g2]) := by
  -- Compare both optimal values as supremums of the same block objective, with the reduced side
  -- first optimizing over the initial block.
  rw [reducedDualProblemValue_eq_sSup_primal, dual_block_proximal_gradient_dual_problem_value_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨y, rfl⟩
    rw [reducedDualObjective_eq_sSup_blockFirstSlice
      (σ := σ) (f := f) (g1 := g1) (g2 := g2) h_problem y]
    refine sSup_le ?_
    rintro _ ⟨z, rfl⟩
    exact le_sSup ⟨![z, y], rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨v, rfl⟩
    exact
      (blockDualObjective_le_reducedDualObjectiveSecond
        (σ := σ)
        (f := f)
        (g1 := g1)
        (g2 := g2)
        h_problem
        v).trans <|
        le_sSup ⟨v 1, rfl⟩

/-- If `y* = (y₁*, y₂*)` is optimal for a two-block dual proximal-gradient problem,
then `y₂*` attains the reduced dual value for `f + g₁`, `g₂`, and the identity map. -/
public theorem reduced_dual_eq_problem_value_of_mem_optimal_set
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    {yStar : Fin 2 → E}
    (hyStar : yStar ∈ Λ*(f, ![g1, g2])) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal
        (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) (yStar 1) =
      dual_based_proximal_gradient_lagrange_dual_problem_value
        (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E) := by
  -- Compare the reduced value at `yStar₂` with the reduced optimum from both sides.
  have hqle : ∀ y : E, (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) y ≤ (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) := by
    intro y
    simpa using
      (dualObjective_le_dualProblemValue
        (f := f + g1)
        (g := g2)
        (LinearMap.id : E →ₗ[ℝ] E)
        y)
  apply le_antisymm
  · exact hqle (yStar 1)
  · calc
      (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) = q_opt(f, ![g1, g2]) := by
        exact
          reducedDualProblemValue_eq_blockDualProblemValue
            (σ := σ)
            (f := f)
            (g1 := g1)
            (g2 := g2)
            h_problem
      _ = q(f, ![g1, g2]) yStar := by
        symm
        exact
          dual_block_proximal_gradient_dual_objective_eq_dual_problem_value_of_mem_optimal_set
            (f := f)
            (g := ![g1, g2])
            hyStar
      _ ≤ (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) (yStar 1) :=
        blockDualObjective_le_reducedDualObjectiveSecond
          (σ := σ)
          (f := f)
          (g1 := g1)
          (g2 := g2)
          h_problem
          yStar

/-- The reduced primal objective `(f + g₁) + g₂` admits a global
minimizer. -/
private lemma existsReducedPrimalMinimizer
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    ∃ xMin : E, IsMinOn ((f + g1) + g2) Set.univ xMin := by
  have hRed :=
    IsDualBlockProximalGradientProblem.toReducedProblem
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
  have hF_strong : is_strongly_convex_function (f + g1) (σ : ℝ) := by
    -- Assemble the strong-convexity predicate for the reduced extended-real function.
    refine (is_strongly_convex_function_iff_strongConvexOn_toReal).2 ?_
    exact ⟨σ.2, hRed.ne_bot, hRed.f_strongly_convex⟩
  have hpRed_strong : is_strongly_convex_function ((f + g1) + g2) (σ : ℝ) := by
    -- Adding the convex second block preserves the strong-convexity modulus.
    simpa [Pi.add_apply] using!
      is_strongly_convex_function_add_of_is_convex_function
        hF_strong
        hRed.g_convex
        (fun x ↦ hRed.g_proper.ne_bot x)
  have hpRed_closed : LowerSemicontinuous ((f + g1) + g2) := by
    -- Lower semicontinuity is also preserved under the pointwise sum.
    simpa [Pi.add_apply] using!
      hRed.f_closed.add'
        hRed.g_closed
        (fun x ↦
          EReal.continuousAt_add
            (Or.inr (hRed.g_proper.ne_bot x))
            (Or.inl (hRed.ne_bot x)))
  rcases IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior h_problem with
    ⟨xHat, hxHat_f, hxHat_g⟩
  have hF_dom : xHat ∈ effective_domain (f + g1) := by
    exact
      intrinsicInterior_subset <|
        IsDualBlockProximalGradientProblem.mem_intrinsicInterior_reducedEffectiveDomain
          (σ := σ)
          (f := f)
          (g1 := g1)
          (g2 := g2)
          h_problem
          hxHat_f
          (hxHat_g 0)
  have hg2_dom : xHat ∈ effective_domain g2 := by
    exact intrinsicInterior_subset (hxHat_g 1)
  have hpRed_dom : xHat ∈ effective_domain ((f + g1) + g2) := by
    refine mem_effective_domain.mpr ?_
    simpa [Pi.add_apply] using
      EReal.add_lt_top
        (ne_of_lt (mem_effective_domain.mp hF_dom))
        (ne_of_lt (mem_effective_domain.mp hg2_dom))
  obtain ⟨xMin, hxMin, _⟩ :=
    existsUnique_isMinOn_univ_of_closed_strongly_convex
      hpRed_strong
      ⟨xHat, hpRed_dom⟩
      hpRed_closed
  exact ⟨xMin, hxMin⟩

/-- For a two-block dual optimum `y*`, any reduced primal argmax point at `y₂*` is a minimizer of
the reduced primal objective `(f + g₁) + g₂`. -/
public theorem isMinOn_of_mem_reduced_argmax_of_mem_optimal_set
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    {yStar : Fin 2 → E}
    (hyStar : yStar ∈ Λ*(f, ![g1, g2]))
    {xStar : E}
    (hxStar : xStar ∈ dual_proximal_gradient_primal_x_argmax
      (f + g1) (LinearMap.id : E →ₗ[ℝ] E) (yStar 1)) :
    IsMinOn ((f + g1) + g2) Set.univ xStar := by
  have hRed :=
    IsDualBlockProximalGradientProblem.toReducedProblem
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
  obtain ⟨xMin, hxMin⟩ :=
    existsReducedPrimalMinimizer
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
  have hxMinRed : IsMinOn ((f + g1) + (g2 ∘ (LinearMap.id : E →ₗ[ℝ] E))) Set.univ xMin := by
    -- Evaluate the coupling term at the identity map.
    simpa [Function.comp, Pi.add_apply, LinearMap.id_apply] using hxMin
  have hqStar :
      (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) (yStar 1) = (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) :=
    reduced_dual_eq_problem_value_of_mem_optimal_set
      (σ := σ)
      (f := f)
      (g1 := g1)
      (g2 := g2)
      h_problem
      hyStar
  have hgap :
      ((((σ : ℝ) / 2) * ‖xStar - xMin‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) - (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) (yStar 1) := by
    -- Apply the reduced-owner dual-gap domination exactly at the optimal second block.
    simpa [Function.comp, Pi.add_apply, LinearMap.id_apply] using
      (half_sigma_sqdist_le_dual_gap_of_primal_argmax
        (f := f + g1)
        (g := g2)
        (A := (LinearMap.id : E →ₗ[ℝ] E))
        σ
        hRed
        (yStar 1)
        xStar
        xMin
        hxStar
        hxMinRed)
  have hgap_zero :
      ((((σ : ℝ) / 2) * ‖xStar - xMin‖ ^ (2 : ℕ) : ℝ) : EReal) ≤ 0 := by
    have hself_le : (dual_based_proximal_gradient_lagrange_dual_problem_value (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) - (dual_based_proximal_gradient_lagrange_dual_objective_primal (f + g1) g2 (LinearMap.id : E →ₗ[ℝ] E)) (yStar 1) ≤ 0 := by
      rw [hqStar]
      exact EReal.sub_self_le_zero
    exact hgap.trans hself_le
  have hsq_le_zero :
      ((σ : ℝ) / 2) * ‖xStar - xMin‖ ^ (2 : ℕ) ≤ 0 := by
    exact EReal.coe_le_coe_iff.mp (by simpa using hgap_zero)
  have hnorm_sq_zero : ‖xStar - xMin‖ ^ (2 : ℕ) = 0 := by
    have hσ_half_pos : 0 < (σ : ℝ) / 2 := by
      exact div_pos σ.2 (by norm_num)
    have hσ_half_nonneg : 0 ≤ (σ : ℝ) / 2 := le_of_lt hσ_half_pos
    have hnorm_sq_nonneg : 0 ≤ ‖xStar - xMin‖ ^ (2 : ℕ) := by
      positivity
    have hmul_nonneg : 0 ≤ ((σ : ℝ) / 2) * ‖xStar - xMin‖ ^ (2 : ℕ) := by
      exact mul_nonneg hσ_half_nonneg hnorm_sq_nonneg
    have hmul_eq_zero : ((σ : ℝ) / 2) * ‖xStar - xMin‖ ^ (2 : ℕ) = 0 := by
      exact le_antisymm hsq_le_zero hmul_nonneg
    have hσ_half_ne : (σ : ℝ) / 2 ≠ 0 := ne_of_gt hσ_half_pos
    exact (mul_eq_zero.mp hmul_eq_zero).resolve_left hσ_half_ne
  have hnorm_zero : ‖xStar - xMin‖ = 0 := by
    have hsq : ‖xStar - xMin‖ * ‖xStar - xMin‖ = 0 := by
      simpa [pow_two] using hnorm_sq_zero
    exact mul_self_eq_zero.mp hsq
  have hx_eq : xStar = xMin := by
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  -- Once the reduced gap vanishes, the argmax witness coincides with the global minimizer.
  simpa [hx_eq] using hxMin
