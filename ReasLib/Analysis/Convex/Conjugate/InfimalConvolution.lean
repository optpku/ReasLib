/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Optimization.Duality.FenchelRockafellar
public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
public import ReasLib.Data.EReal.Function
public import ReasLib.Topology.Instances.EReal.Function
public import ReasLib.Data.EReal.Infimum

/-!
# Fenchel conjugation and infimal convolution

The conjugate of an infimal convolution is the sum of the conjugates for
functions that never take negative infinity. For a proper convex
extended-real function and an everywhere finite convex summand, the
conjugate of the sum is the infimal convolution of the conjugates. The module
also uses biconjugation to recover an everywhere finite convex infimal
convolution from the sum of the conjugates via the bidual evaluation map.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
-/

@[expose] public section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Linearity of a dual pairing separates the infimal-convolution integrand into two terms. -/
lemma infimalConvolutionConjugateIntegrand_eq_sum
    (h₁ h₂ : E → EReal) (hh₁_ne_bot : ∀ x, h₁ x ≠ ⊥) (hh₂_ne_bot : ∀ x, h₂ x ≠ ⊥)
    (y : Module.Dual ℝ E) (u v : E) :
    (y (u + v) : EReal) - (h₁ u + h₂ v) =
      ((y u : EReal) - h₁ u) + ((y v : EReal) - h₂ v) := by
  have hpair : ((y (u + v) : ℝ) : EReal) = (y u : EReal) + (y v : EReal) := by
    simp [map_add, EReal.coe_add]
  rw [hpair]
  rw [sub_eq_add_neg]
  rw [EReal.neg_add (.inl (hh₁_ne_bot u)) (.inr (hh₂_ne_bot v))]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Reindexing the conjugate integrand after the change of variables `x = u + v` gives a
supremum over the product of the two primal spaces. -/
lemma infimalConvolutionConjugate_iSup_eq_productObjective
    (h₁ h₂ : E → EReal) (hh₁_ne_bot : ∀ x, h₁ x ≠ ⊥) (hh₂_ne_bot : ∀ x, h₂ x ≠ ⊥)
    (y : Module.Dual ℝ E) :
    (⨆ x, ⨆ u, (y x : EReal) - (h₁ u + h₂ (x - u))) =
      ⨆ p : E × E, (((y p.1 : EReal) - h₁ p.1) + ((y p.2 : EReal) - h₂ p.2)) := by
  rw [iSup_prod']
  refine le_antisymm ?_ ?_
  · refine iSup_le fun xu ↦ ?_
    have hdecomp : xu.2 + (xu.1 - xu.2) = xu.1 := by
      simp [sub_eq_add_neg, add_left_comm]
    calc
      (y xu.1 : EReal) - (h₁ xu.2 + h₂ (xu.1 - xu.2))
        = (y (xu.2 + (xu.1 - xu.2)) : EReal) - (h₁ xu.2 + h₂ (xu.1 - xu.2)) := by rw [hdecomp]
      _ = ((y xu.2 : EReal) - h₁ xu.2) + ((y (xu.1 - xu.2) : EReal) - h₂ (xu.1 - xu.2)) :=
            infimalConvolutionConjugateIntegrand_eq_sum h₁ h₂ hh₁_ne_bot hh₂_ne_bot y xu.2 (xu.1 - xu.2)
      _ ≤ ⨆ p : E × E, (((y p.1 : EReal) - h₁ p.1) + ((y p.2 : EReal) - h₂ p.2)) :=
            le_iSup_of_le (xu.2, xu.1 - xu.2) le_rfl
  · refine iSup_le fun p ↦ ?_
    have hsub : (p.1 + p.2) - p.1 = p.2 := by simp [sub_eq_add_neg, add_assoc]
    refine le_iSup_of_le (p.1 + p.2, p.1) ?_
    calc
      ((y p.1 : EReal) - h₁ p.1) + ((y p.2 : EReal) - h₂ p.2)
        = (y (p.1 + p.2) : EReal) - (h₁ p.1 + h₂ p.2) := by
            symm
            exact infimalConvolutionConjugateIntegrand_eq_sum h₁ h₂ hh₁_ne_bot hh₂_ne_bot y p.1 p.2
      _ = (y (p.1 + p.2) : EReal) - (h₁ p.1 + h₂ ((p.1 + p.2) - p.1)) := by rw [hsub]
      _ ≤ (y (p.1 + p.2) : EReal) - (h₁ p.1 + h₂ ((p.1 + p.2) - p.1)) := le_rfl

/-- If both summands avoid bottom, the Fenchel conjugate of their infimal convolution is the
pointwise sum of their Fenchel conjugates. -/
theorem conjugate_function_infimal_convolution_eq_add
    (h₁ h₂ : E → EReal) (hh₁_ne_bot : ∀ x, h₁ x ≠ ⊥) (hh₂_ne_bot : ∀ x, h₂ x ≠ ⊥) :
    conjugate_function (h₁ □ h₂) = conjugate_function h₁ + conjugate_function h₂ := by
  funext y
  calc
    conjugate_function (h₁ □ h₂) y = ⨆ x : E, (y x : EReal) - (h₁ □ h₂) x := by
      rw [conjugate_function_apply, sSup_range]
    _ = ⨆ x : E, (y x : EReal) - ⨅ u : E, h₁ u + h₂ (x - u) := by simp [infimal_convolution_apply]
    _ = ⨆ x : E, ⨆ u : E, (y x : EReal) - (h₁ u + h₂ (x - u)) := by
      refine iSup_congr fun x ↦ ?_
      simpa using (erealReal_sub_iInf_eq_iSup_sub (r := y x) (φ := fun u : E ↦ h₁ u + h₂ (x - u)))
    _ = ⨆ p : E × E, (((y p.1 : EReal) - h₁ p.1) + ((y p.2 : EReal) - h₂ p.2)) :=
      infimalConvolutionConjugate_iSup_eq_productObjective h₁ h₂ hh₁_ne_bot hh₂_ne_bot y
    _ = (⨆ u : E, (y u : EReal) - h₁ u) + ⨆ v : E, (y v : EReal) - h₂ v := by
      simpa using (EReal.iSup_add_eq_iSup_prod (u := fun u : E ↦ (y u : EReal) - h₁ u)
        (v := fun v : E ↦ (y v : EReal) - h₂ v)).symm
    _ = conjugate_function h₁ y + conjugate_function h₂ y := by
      rw [conjugate_function_apply, conjugate_function_apply, sSup_range, sSup_range]
    _ = (conjugate_function h₁ + conjugate_function h₂) y := rfl

/-- For proper extended-real-valued functions, the conjugate of infimal convolution is the sum of
the two conjugates. -/
theorem conjugate_function_infimal_convolution_eq_add_of_proper
    (h₁ h₂ : E → EReal) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₂_proper : IsProperExtendedRealFunction h₂) :
    conjugate_function (h₁ □ h₂) = conjugate_function h₁ + conjugate_function h₂ :=
  conjugate_function_infimal_convolution_eq_add h₁ h₂ hh₁_proper.ne_bot hh₂_proper.ne_bot

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An everywhere-real-valued infimal convolution agrees with the canonical `toEReal` lift of its `toReal` model. -/
lemma infimalConvolution_eq_toEReal_toReal
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal)) :
    (h₁ □ h₂.toEReal) = (fun x ↦ ((h₁ □ h₂.toEReal) x).toReal).toEReal := by
  -- Normalize each pointwise value by ruling out both infinite endpoints.
  funext x
  rcases hreal x with ⟨r, hr⟩
  have hx_ne_top : (h₁ □ h₂.toEReal) x ≠ ⊤ := by
    rw [hr]
    exact EReal.coe_ne_top r
  have hx_ne_bot : (h₁ □ h₂.toEReal) x ≠ ⊥ := by
    rw [hr]
    exact EReal.coe_ne_bot r
  -- Once the value is finite, `toReal` followed by the canonical coercion returns the same point.
  simpa [Function.toEReal] using (EReal.coe_toReal hx_ne_top hx_ne_bot).symm

/-- A convex, everywhere-real-valued infimal convolution is lower semicontinuous. -/
lemma lowerSemicontinuous_infimalConvolution_of_realValued
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal)) :
    LowerSemicontinuous (h₁ □ h₂.toEReal) := by
  let f : E → EReal := h₁ □ h₂.toEReal
  let g : E → ℝ := fun x ↦ (f x).toReal
  -- The infimal convolution is convex under the stated hypotheses.
  have hf_convex : is_convex_function f := by
    dsimp [f]
    simpa [Function.toEReal] using infimal_convolution_is_convex h₁ h₂ hh₁_convex hh₂_convex
  -- The real-valued hypothesis excludes `-∞` pointwise.
  have hf_ne_bot : ∀ x, f x ≠ ⊥ := by
    intro x
    rcases hreal x with ⟨r, hr⟩
    dsimp [f] at hr ⊢
    rw [hr]
    exact EReal.coe_ne_bot r
  -- The same hypothesis identifies the effective domain with the whole space.
  have hdom : effective_domain f = Set.univ := by
    ext x
    constructor
    · intro hx
      simp
    · intro hx
      refine mem_effective_domain.mpr ?_
      rcases hreal x with ⟨r, hr⟩
      dsimp [f] at hr ⊢
      rw [hr]
      exact EReal.coe_lt_top r
  -- Convexity of the finite-valued real model now holds on the whole space.
  have hg_convex_dom : ConvexOn ℝ (effective_domain f) g := by
    dsimp [g]
    exact convexOn_toReal_of_is_convex_function hf_convex (fun x _ ↦ hf_ne_bot x)
  have hg_convex : ConvexOn ℝ Set.univ g := by
    simpa [hdom] using hg_convex_dom
  -- Finite-dimensional convexity on `univ` upgrades to continuity.
  have hg_cont : Continuous g := by
    simpa [continuousOn_univ] using ConvexOn.continuousOn isOpen_univ hg_convex
  have hf_eq : f = g.toEReal := by
    simpa [f, g] using infimalConvolution_eq_toEReal_toReal h₁ h₂ hreal
  -- Lower semicontinuity is preserved by the canonical `toEReal` lift of a continuous function.
  have hf_lsc : LowerSemicontinuous f := by
    rw [hf_eq]
    exact Function.toEReal_lowerSemicontinuous_of_continuous hg_cont
  simpa [f] using hf_lsc

/-- For a proper convex extended-real-valued function `h₁` and a convex real-valued function `h₂` whose infimal convolution is everywhere real-valued, the convolution equals the conjugate of the sum of conjugates transported through the canonical bidual equivalence. -/
theorem infimal_convolution_eq_dual_conjugate_of_sum_conjugates
    (h₁ : E → EReal) (h₂ : E → ℝ) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal)) :
    (h₁ □ h₂.toEReal) =
      conjugate_function
        (conjugate_function h₁ + conjugate_function h₂.toEReal)
        ∘ Module.evalEquiv ℝ E := by
  let f : E → EReal := h₁ □ h₂.toEReal
  have hf_closed : LowerSemicontinuous f := by
    dsimp [f]
    exact
      lowerSemicontinuous_infimalConvolution_of_realValued
        h₁ h₂ hh₁_convex hh₂_convex hreal
  have hf_convex : is_convex_function f := by
    dsimp [f]
    simpa [Function.toEReal] using infimal_convolution_is_convex h₁ h₂ hh₁_convex hh₂_convex
  have hf_proper : IsProperExtendedRealFunction f := by
    refine ⟨?_, ?_⟩
    · intro x
      rcases hreal x with ⟨r, hr⟩
      dsimp [f] at hr ⊢
      rw [hr]
      exact EReal.coe_ne_bot r
    · rcases hreal 0 with ⟨r, hr⟩
      refine ⟨0, mem_effective_domain.mpr ?_⟩
      dsimp [f] at hr ⊢
      rw [hr]
      exact EReal.coe_lt_top r
  have hf_biconjugate : f = biconjugate_function f := by
    simpa using
      (biconjugate_function_eq_self_of_proper_closed_convex
        f hf_proper hf_closed hf_convex).symm
  change f =
    conjugate_function
      (conjugate_function h₁ + conjugate_function h₂.toEReal)
      ∘ Module.evalEquiv ℝ E
  calc
    f = biconjugate_function f := hf_biconjugate
    _ =
        conjugate_function
          (conjugate_function h₁ + conjugate_function h₂.toEReal)
          ∘ Module.evalEquiv ℝ E := by
            ext x
            rw [biconjugate_function]
            rw [conjugate_function_infimal_convolution_eq_add_of_proper
              h₁ h₂.toEReal hh₁_proper (Function.toEReal_isProper h₂)]
            simp [Function.comp]

/-- Pointwise evaluation of the dual-conjugate identity at `Module.Dual.eval ℝ E x`. -/
theorem infimal_convolution_eq_dual_conjugate_of_sum_conjugates_apply
    (h₁ : E → EReal) (h₂ : E → ℝ) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂)
    (hreal : ∀ x, ∃ r : ℝ, (h₁ □ h₂.toEReal) x = (r : EReal))
    (x : E) :
    (h₁ □ h₂.toEReal) x =
      conjugate_function
        (conjugate_function h₁ + conjugate_function h₂.toEReal)
        (Module.Dual.eval ℝ E x) := by
  simpa [Function.comp] using
    congrArg (fun f : E → EReal ↦ f x)
      (infimal_convolution_eq_dual_conjugate_of_sum_conjugates
        h₁ h₂ hh₁_proper hh₁_convex hh₂_convex hreal)

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- If `h₁` is proper and convex and `h₂` is real-valued and convex, the conjugate of their pointwise sum is the infimal convolution of their conjugates, with `h₂` lifted canonically to EReal. -/
omit [FiniteDimensional ℝ E] in
/-- Negating the infimum of an affine perturbation range recovers the Fenchel conjugate. -/
private theorem erealSInfRangeSubPairingEqNegConjugate
    (f : E → EReal) (y : Module.Dual ℝ E) :
    sInf (Set.range fun x : E ↦ f x - (y x : EReal)) = -conjugate_function f y := by
  -- Rewrite the affine-perturbation range as the negation of the conjugate-defining range.
  have hrange :
      Set.range (fun x : E ↦ f x - (y x : EReal)) =
        -Set.range (fun x : E ↦ (y x : EReal) - f x) := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨x, rfl⟩
      rw [Set.mem_neg]
      refine ⟨x, ?_⟩
      have hy_ne_bot : (y x : EReal) ≠ ⊥ := by
        simp
      have hy_ne_top : (y x : EReal) ≠ ⊤ := by
        simp
      have hneg : -(f x - (y x : EReal)) = ((y x : EReal) - f x) := by
        have hraw : -(f x - (y x : EReal)) = -f x + (y x : EReal) := by
          exact EReal.neg_sub (Or.inr hy_ne_bot) (Or.inr hy_ne_top)
        simpa [sub_eq_add_neg, add_comm] using hraw
      simpa using hneg.symm
    · rw [Set.mem_neg]
      intro hr
      rcases hr with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have hy_ne_bot : (y x : EReal) ≠ ⊥ := by
        simp
      have hy_ne_top : (y x : EReal) ≠ ⊤ := by
        simp
      have hneg : -(f x - (y x : EReal)) = ((y x : EReal) - f x) := by
        have hraw : -(f x - (y x : EReal)) = -f x + (y x : EReal) := by
          exact EReal.neg_sub (Or.inr hy_ne_bot) (Or.inr hy_ne_top)
        simpa [sub_eq_add_neg, add_comm] using hraw
      have hr' : ((y x : EReal) - f x) = -r := by
        simpa using hx
      calc
        f x - (y x : EReal) = -(((y x : EReal) - f x)) := by
              simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hneg
        _ = -(-r) := by rw [hr']
        _ = r := by simp
  -- Translate the infimum of the negated range into the negative supremum from the conjugate.
  rw [hrange, ereal_sInf_neg, conjugate_function_apply]

omit [FiniteDimensional ℝ E] in
/-- Evaluating the conjugate of a sum with a real-valued term reduces to the negated infimum of the shifted primal function. -/
private theorem conjugateFunctionAddEval_eq_negSInfShifted
    (h₁ : E → EReal) (h₂ : E → ℝ) (y : Module.Dual ℝ E) :
    conjugate_function (fun x ↦ h₁ x + h₂.toEReal x) y =
      -sInf (Set.range fun x : E ↦ h₁ x + Function.toEReal (fun z ↦ h₂ z - y z) x) := by
  let f : E → EReal := fun x ↦ h₁ x + h₂.toEReal x
  have hsInf :
      sInf (Set.range fun x : E ↦ f x - (y x : EReal)) = -conjugate_function f y :=
    erealSInfRangeSubPairingEqNegConjugate f y
  have hrange :
      Set.range (fun x : E ↦ f x - (y x : EReal)) =
        Set.range (fun x : E ↦ h₁ x + Function.toEReal (fun z ↦ h₂ z - y z) x) := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      simp [f, Function.toEReal, sub_eq_add_neg, add_assoc]
    · intro hr
      rcases hr with ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      simp [f, Function.toEReal, sub_eq_add_neg, add_assoc]
  -- Normalize the conjugate evaluation into the primal objective used by Fenchel duality.
  have hsInfNeg :
      -sInf (Set.range fun x : E ↦ f x - (y x : EReal)) = conjugate_function f y := by
    simpa using congrArg Neg.neg hsInf
  calc
    conjugate_function (fun x ↦ h₁ x + h₂.toEReal x) y
        = -sInf (Set.range fun x : E ↦ f x - (y x : EReal)) := by
            simpa [f] using hsInfNeg.symm
    _ = -sInf (Set.range fun x : E ↦ h₁ x + Function.toEReal (fun z ↦ h₂ z - y z) x) := by
            rw [hrange]

omit [FiniteDimensional ℝ E] in
/-- The canonical EReal lift of a finite affine shift is a proper extended-real function. -/
private theorem shiftedRealLiftIsProper
    (h₂ : E → ℝ) (y : Module.Dual ℝ E) :
    IsProperExtendedRealFunction (Function.toEReal (fun x ↦ h₂ x - y x)) := by
  -- The shifted perturbation is finite everywhere, so the canonical properness theorem applies.
  simpa using Function.toEReal_isProper (fun x : E ↦ h₂ x - y x)

omit [FiniteDimensional ℝ E] in
/-- Subtracting a linear functional preserves convexity before applying the canonical EReal lift. -/
private theorem shiftedRealLiftIsConvex
    (h₂ : E → ℝ) (hh₂_convex : ConvexOn ℝ Set.univ h₂) (y : Module.Dual ℝ E) :
    is_convex_function (Function.toEReal (fun x ↦ h₂ x - y x)) := by
  -- Combine the convexity of `h₂` with the concavity of the linear functional `y`.
  have hconcave : ConcaveOn ℝ Set.univ (fun x : E ↦ y x) :=
    y.concaveOn convex_univ
  exact Function.toEReal_isConvexFunction (hh₂_convex.sub hconcave)

omit [FiniteDimensional ℝ E] in
/-- The conjugate of an affine-shifted EReal lift transforms by translation of the dual argument. -/
private theorem conjugateFunction_shiftedRealLift
    (h₂ : E → ℝ) (y z : Module.Dual ℝ E) :
    conjugate_function (Function.toEReal (fun x ↦ h₂ x - y x)) (-z) =
      conjugate_function h₂.toEReal (y - z) := by
  have hsInfShifted :
      sInf (Set.range fun x : E ↦ Function.toEReal (fun w ↦ h₂ w - y w) x - (((-z) x : ℝ) : EReal)) =
        -conjugate_function (Function.toEReal (fun x ↦ h₂ x - y x)) (-z) :=
    erealSInfRangeSubPairingEqNegConjugate (Function.toEReal (fun x ↦ h₂ x - y x)) (-z)
  have hpoint :
      ∀ x : E,
        Function.toEReal (fun w ↦ h₂ w - y w) x - (((-z) x : ℝ) : EReal) =
          h₂.toEReal x - (((y - z) x : ℝ) : EReal) := by
    intro x
    change ((((h₂ x - y x) - (-z x) : ℝ)) : EReal) =
      (((h₂ x - (y - z) x : ℝ)) : EReal)
    congr 1
    have hyz : (y - z) x = y x - z x := by
      simp
    rw [hyz]
    ring_nf
  have hrange :
      Set.range
          (fun x : E ↦ Function.toEReal (fun w ↦ h₂ w - y w) x - (((-z) x : ℝ) : EReal)) =
        Set.range (fun x : E ↦ h₂.toEReal x - (((y - z) x : ℝ) : EReal)) := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨x, rfl⟩
      exact ⟨x, (hpoint x).symm⟩
    · intro hr
      rcases hr with ⟨x, rfl⟩
      exact ⟨x, hpoint x⟩
  have hsInfBase :
      sInf (Set.range fun x : E ↦ h₂.toEReal x - (((y - z) x : ℝ) : EReal)) =
        -conjugate_function h₂.toEReal (y - z) :=
    erealSInfRangeSubPairingEqNegConjugate h₂.toEReal (y - z)
  -- Normalize both conjugates to the same shifted infimum and compare those normal forms.
  have hsInfShiftedNeg :
      -sInf
          (Set.range
            fun x : E ↦ Function.toEReal (fun w ↦ h₂ w - y w) x - (((-z) x : ℝ) : EReal)) =
        conjugate_function (Function.toEReal (fun x ↦ h₂ x - y x)) (-z) := by
    simpa using congrArg Neg.neg hsInfShifted
  have hsInfBaseNeg :
      -sInf (Set.range fun x : E ↦ h₂.toEReal x - (((y - z) x : ℝ) : EReal)) =
        conjugate_function h₂.toEReal (y - z) := by
    simpa using congrArg Neg.neg hsInfBase
  calc
    conjugate_function (Function.toEReal (fun x ↦ h₂ x - y x)) (-z)
        = -sInf
            (Set.range
              fun x : E ↦ Function.toEReal (fun w ↦ h₂ w - y w) x - (((-z) x : ℝ) : EReal)) := by
            simpa using hsInfShiftedNeg.symm
    _ = -sInf (Set.range fun x : E ↦ h₂.toEReal x - (((y - z) x : ℝ) : EReal)) := by
            rw [hrange]
    _ = conjugate_function h₂.toEReal (y - z) := by
            simpa using hsInfBaseNeg

omit [FiniteDimensional ℝ E] in
/-- The canonical EReal lift of a finite function has full effective domain. -/
private theorem shiftedRealLiftEffectiveDomain_eq_univ
    (h₂ : E → ℝ) (y : Module.Dual ℝ E) :
    effective_domain (Function.toEReal (fun x ↦ h₂ x - y x)) = Set.univ := by
  -- Every value of the real-valued perturbation stays finite after the `toEReal` lift.
  ext x
  constructor
  · intro _
    simp
  · intro _
    simpa [effective_domain, Function.toEReal, EReal.coe_sub] using
      (EReal.coe_lt_top (h₂ x - y x))

/-- The relative-interior qualification holds when one function has full effective domain. -/
private theorem shiftedRealLiftQualification
    (h₁ : E → EReal) (h₂ : E → ℝ) (y : Module.Dual ℝ E)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) :
    (intrinsicInterior ℝ (effective_domain h₁) ∩
      intrinsicInterior ℝ (effective_domain (Function.toEReal (fun x ↦ h₂ x - y x)))).Nonempty := by
  -- Take a relative-interior witness from the proper convex effective domain of `h₁`.
  rcases
      (intrinsicInterior_nonempty
        (effective_domain_convex_of_is_convex_function hh₁_convex)).2
        hh₁_proper.effective_domain_nonempty with
    ⟨x₀, hx₀⟩
  refine ⟨x₀, hx₀, ?_⟩
  rw [shiftedRealLiftEffectiveDomain_eq_univ]
  -- The whole space has nonempty interior, hence nonempty intrinsic interior.
  exact interior_subset_intrinsicInterior (by simp [interior_univ])

/-- The Fenchel dual objective of an affine-shifted finite perturbation is the negative infimal-convolution integrand. -/
private theorem fenchelDualObjective_shiftedRealLift
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (y z : Module.Dual ℝ E) :
    fenchel_dual_objective h₁ (Function.toEReal (fun x ↦ h₂ x - y x)) z =
      -(conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)) := by
  have hh₁_conj_ne_bot : conjugate_function h₁ z ≠ ⊥ :=
    conjugate_function_ne_bot_of_proper h₁ hh₁_proper z
  have hh₂_conj_ne_bot : conjugate_function h₂.toEReal (y - z) ≠ ⊥ :=
    conjugate_function_ne_bot_of_proper h₂.toEReal (Function.toEReal_isProper h₂) (y - z)
  -- Rewrite the owner-level dual objective into the shifted-conjugate normal form.
  calc
    fenchel_dual_objective h₁ (Function.toEReal (fun x ↦ h₂ x - y x)) z
        = -conjugate_function h₁ z -
            conjugate_function (Function.toEReal (fun x ↦ h₂ x - y x)) (-z) := by
            rw [fenchel_dual_objective_apply]
    _ = -conjugate_function h₁ z - conjugate_function h₂.toEReal (y - z) := by
            rw [conjugateFunction_shiftedRealLift]
    _ = -(conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)) := by
            rw [(EReal.neg_add (.inl hh₁_conj_ne_bot) (.inr hh₂_conj_ne_bot)).symm]

/-- If `h₁` is proper and convex and `h₂` is real-valued and convex, the conjugate of their pointwise sum is the infimal convolution of their conjugates, with `h₂` lifted canonically to EReal. -/
theorem conjugate_function_add_eq_infimal_convolution
    (h₁ : E → EReal) (h₂ : E → ℝ) (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_convex : is_convex_function h₁) (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    conjugate_function (fun x ↦ h₁ x + h₂.toEReal x) =
      conjugate_function h₁ □ conjugate_function h₂.toEReal := by
  ext y
  let g_y : E → EReal := Function.toEReal (fun x ↦ h₂ x - y x)
  have hg_proper : IsProperExtendedRealFunction g_y := by
    -- The shifted perturbation is finite-valued everywhere.
    simpa [g_y] using shiftedRealLiftIsProper h₂ y
  have hg_convex : is_convex_function g_y := by
    -- Subtracting a linear functional preserves convexity before the `toEReal` lift.
    simpa [g_y] using shiftedRealLiftIsConvex h₂ hh₂_convex y
  have hqual :
      (intrinsicInterior ℝ (effective_domain h₁) ∩
        intrinsicInterior ℝ (effective_domain g_y)).Nonempty := by
    -- The qualification reduces to the nonempty relative interior of `effective_domain h₁`.
    simpa [g_y] using shiftedRealLiftQualification h₁ h₂ y hh₁_proper hh₁_convex
  have hdualRange :
      Set.range (fenchel_dual_objective h₁ g_y) =
        Set.range fun z : Module.Dual ℝ E ↦
          -(conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)) := by
    -- Normalize each dual objective value into the infimal-convolution integrand.
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, by
        simpa [g_y] using (fenchelDualObjective_shiftedRealLift h₁ h₂ hh₁_proper y z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, by simpa [g_y] using fenchelDualObjective_shiftedRealLift h₁ h₂ hh₁_proper y z⟩
  have hnegIntegrandRange :
      Set.range
          (fun z : Module.Dual ℝ E ↦
            -(conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z))) =
        -Set.range
          (fun z : Module.Dual ℝ E ↦
            conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)) := by
    -- The negated dual integrands are exactly the pointwise negation of the positive range.
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      rw [Set.mem_neg]
      simp
    · rw [Set.mem_neg]
      rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      simpa using congrArg Neg.neg hz
  -- Evaluate the conjugate pointwise and then invoke Fenchel duality for the shifted perturbation.
  calc
    conjugate_function (fun x ↦ h₁ x + h₂.toEReal x) y
        = -sInf (Set.range fun x : E ↦ h₁ x + g_y x) := by
            simpa [g_y] using conjugateFunctionAddEval_eq_negSInfShifted h₁ h₂ y
    _ = -fenchel_dual_problem_value h₁ g_y := by
            rw [fenchel_duality_value_eq h₁ g_y hh₁_proper hg_proper hh₁_convex hg_convex hqual]
    _ = -sSup (Set.range (fenchel_dual_objective h₁ g_y)) := by
            rw [fenchel_dual_problem_value_eq_sSup]
    _ = -sSup
          (Set.range fun z : Module.Dual ℝ E ↦
            -(conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z))) := by
            rw [hdualRange]
    _ = -sSup
          (-Set.range
            (fun z : Module.Dual ℝ E ↦
              conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z))) := by
            rw [hnegIntegrandRange]
    _ = sInf
          (Set.range fun z : Module.Dual ℝ E ↦
            conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)) := by
            simpa using
              (ereal_sInf_neg
                (-Set.range
                  (fun z : Module.Dual ℝ E ↦
                    conjugate_function h₁ z + conjugate_function h₂.toEReal (y - z)))).symm
    _ = (conjugate_function h₁ □ conjugate_function h₂.toEReal) y := by
            rw [infimal_convolution_apply, sInf_range]

/-- A real-valued function that is convex on the whole finite-dimensional space has a
lower-semicontinuous lift to `EReal`. -/
lemma toERealLowerSemicontinuousOfConvexOnUniv
    {h₂ : E → ℝ} (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    LowerSemicontinuous h₂.toEReal := by
  -- Finite-dimensional convex functions are continuous on the whole space.
  have hh₂_continuous : Continuous h₂ := by
    simpa [continuousOn_univ] using ConvexOn.continuousOn isOpen_univ hh₂_convex
  -- The canonical `EReal` lift preserves lower semicontinuity.
  simpa [Function.toEReal] using
    Function.toEReal_lowerSemicontinuous_of_continuous hh₂_continuous

omit [FiniteDimensional ℝ E] in
/-- Adding an everywhere-finite convex real perturbation preserves extended-real convexity. -/
lemma isConvexFunctionAddRealLift
    {h₁ : E → EReal} {h₂ : E → ℝ}
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    is_convex_function (fun x ↦ h₁ x + h₂.toEReal x) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  -- Shift the real epigraph height by the finite perturbation and use convexity of each summand.
  have hh₁_epigraph :
      Convex ℝ {p : E × ℝ | h₁ p.1 ≤ (p.2 : EReal)} :=
    (is_convex_function_iff_convex_real_epigraph h₁).1 hh₁_convex
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, r⟩
  rcases q with ⟨y, s⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Set.mem_ofPred_eq] at hp hq ⊢
  have hx_shifted : h₁ x ≤ ((r - h₂ x : ℝ) : EReal) := by
    have hp_cancel := add_le_add_right hp (((-h₂ x : ℝ) : EReal))
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, ← EReal.coe_neg,
      ← EReal.coe_add] using hp_cancel
  have hy_shifted : h₁ y ≤ ((s - h₂ y : ℝ) : EReal) := by
    have hq_cancel := add_le_add_right hq (((-h₂ y : ℝ) : EReal))
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, ← EReal.coe_neg,
      ← EReal.coe_add] using hq_cancel
  have hx_mem : (x, r - h₂ x) ∈ {p : E × ℝ | h₁ p.1 ≤ (p.2 : EReal)} := by
    simpa using hx_shifted
  have hy_mem : (y, s - h₂ y) ∈ {p : E × ℝ | h₁ p.1 ≤ (p.2 : EReal)} := by
    simpa using hy_shifted
  have hz_shifted_mem := hh₁_epigraph hx_mem hy_mem ha hb hab
  have hz_shifted :
      h₁ (a • x + b • y) ≤ ((a * (r - h₂ x) + b * (s - h₂ y) : ℝ) : EReal) := by
    simpa [smul_eq_mul] using hz_shifted_mem
  have hx_univ : x ∈ Set.univ := by simp
  have hy_univ : y ∈ Set.univ := by simp
  have hh₂_combo :
      h₂ (a • x + b • y) ≤ a * h₂ x + b * h₂ y := by
    simpa [smul_eq_mul] using hh₂_convex.2 hx_univ hy_univ ha hb hab
  calc
    h₁ (a • x + b • y) + (h₂ (a • x + b • y) : EReal)
        ≤ ((a * (r - h₂ x) + b * (s - h₂ y) : ℝ) : EReal)
          + ((a * h₂ x + b * h₂ y : ℝ) : EReal) := by
            exact add_le_add hz_shifted (by exact_mod_cast hh₂_combo)
    _ = ((a * (r - h₂ x) + b * (s - h₂ y) + (a * h₂ x + b * h₂ y) : ℝ) : EReal) := by
      rw [← EReal.coe_add]
    _ = ((a * r + b * s : ℝ) : EReal) := by
      congr 1
      ring

/-- The sum of a lower-semicontinuous convex extended-real function and a finite convex perturbation is lower-semicontinuous and convex. -/
lemma addRealLiftClosedConvex
    {h₁ : E → EReal} {h₂ : E → ℝ}
    (hh₁_closed : LowerSemicontinuous h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    LowerSemicontinuous (fun x ↦ h₁ x + h₂.toEReal x) ∧
      is_convex_function (fun x ↦ h₁ x + h₂.toEReal x) := by
  constructor
  · -- Lower semicontinuity is stable under addition once the finite-valued summand supplies
    -- continuity of `EReal` addition at every point.
    have hh₂_closed : LowerSemicontinuous h₂.toEReal :=
      toERealLowerSemicontinuousOfConvexOnUniv hh₂_convex
    refine hh₁_closed.add' hh₂_closed ?_
    intro x
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  · -- Convexity is the specialized epigraph argument from `isConvexFunctionAddRealLift`.
    exact isConvexFunctionAddRealLift hh₁_convex hh₂_convex

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma isProperExtendedRealFunction_addRealLift
    {h₁ : E → EReal} {h₂ : E → ℝ}
    (hh₁_proper : IsProperExtendedRealFunction h₁) :
    IsProperExtendedRealFunction (fun x ↦ h₁ x + h₂.toEReal x) := by
  refine ⟨?_, ?_⟩
  · intro x
    cases hx : h₁ x with
    | bot =>
        exact False.elim (hh₁_proper.ne_bot x hx)
    | coe r =>
        rw [Function.toEReal, EReal.add_ne_bot_iff]
        exact ⟨EReal.coe_ne_bot r, EReal.coe_ne_bot (h₂ x)⟩
    | top =>
        simp [Function.toEReal]
  · rcases hh₁_proper.effective_domain_nonempty with ⟨x, hx⟩
    have hx_top : h₁ x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
    lift h₁ x to ℝ using ⟨hx_top, hh₁_proper.ne_bot x⟩ with r hr
    refine ⟨x, ?_⟩
    rw [mem_effective_domain, ← hr]
    simpa [Function.toEReal, EReal.coe_add] using EReal.coe_lt_top (r + h₂ x)

-- Proof sketch: let `f := fun x ↦ h₁ x + h₂.toEReal x`. Because `h₂` is real-valued convex on
-- the whole space, it is continuous and hence lower semicontinuous in the finite-dimensional
-- setting, so `f` is again closed and convex. Apply the chapter-owner biconjugation theorem to
-- `f`, then rewrite `f*` using the preceding source-facing conjugate-of-sum theorem
-- `conjugate_function_add_eq_infimal_convolution`.
/-- A proper lower-semicontinuous convex extended-real function plus a finite convex perturbation equals the conjugate of the infimal convolution of the conjugates. -/
theorem proper_closed_convex_add_real_convex_eq_conjugate_infimal_convolution
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_closed : LowerSemicontinuous h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    (fun x ↦ h₁ x + h₂.toEReal x) =
      fun x ↦
        conjugate_function
          (conjugate_function h₁ □ conjugate_function h₂.toEReal)
          (Module.Dual.eval ℝ E x) := by
  -- First identify the summed function with its biconjugate via the closed/convex owner theorem.
  rcases addRealLiftClosedConvex hh₁_closed hh₁_convex hh₂_convex with
    ⟨hsum_closed, hsum_convex⟩
  have hsum_proper :
      IsProperExtendedRealFunction (fun x ↦ h₁ x + h₂.toEReal x) :=
    isProperExtendedRealFunction_addRealLift hh₁_proper
  have hsum_biconjugate :
      (fun x ↦ h₁ x + h₂.toEReal x) =
        biconjugate_function (fun x ↦ h₁ x + h₂.toEReal x) := by
    simpa using
      (biconjugate_function_eq_self_of_proper_closed_convex
        (fun x ↦ h₁ x + h₂.toEReal x) hsum_proper hsum_closed hsum_convex).symm
  -- Then rewrite the inner conjugate by the Chapter 4 sum formula.
  calc
    (fun x ↦ h₁ x + h₂.toEReal x)
        = biconjugate_function (fun x ↦ h₁ x + h₂.toEReal x) := hsum_biconjugate
    _ = fun x ↦
          conjugate_function
            (conjugate_function h₁ □ conjugate_function h₂.toEReal)
            (Module.Dual.eval ℝ E x) := by
              ext x
              rw [biconjugate_function]
              rw [conjugate_function_add_eq_infimal_convolution
                h₁ h₂ hh₁_proper hh₁_convex hh₂_convex]

-- Proof sketch: apply the chapter biconjugation theorem directly to the sum
-- `fun x ↦ h₁ x + h₂.toEReal x`. This is the owner-form companion to the explicit
-- source-facing formula in `proper_closed_convex_add_real_convex_eq_conjugate_infimal_convolution`,
-- and the Chapter 4 owner `biconjugate_function_eq_self_of_proper_closed_convex` keeps the
-- textbook properness hypothesis explicit at this companion layer as well.
/-- A proper lower-semicontinuous convex function plus a finite convex perturbation equals its biconjugate. -/
theorem proper_closed_convex_add_real_convex_eq_biconjugate
    (h₁ : E → EReal) (h₂ : E → ℝ)
    (hh₁_proper : IsProperExtendedRealFunction h₁)
    (hh₁_closed : LowerSemicontinuous h₁)
    (hh₁_convex : is_convex_function h₁)
    (hh₂_convex : ConvexOn ℝ Set.univ h₂) :
    (fun x ↦ h₁ x + h₂.toEReal x) = biconjugate_function (fun x ↦ h₁ x + h₂.toEReal x) := by
  -- Route correction: the companion theorem uses the proper/closed/convex owner directly, without
  -- re-running the source-facing conjugate-of-sum theorem.
  rcases addRealLiftClosedConvex hh₁_closed hh₁_convex hh₂_convex with
    ⟨hsum_closed, hsum_convex⟩
  have hsum_proper :
      IsProperExtendedRealFunction (fun x ↦ h₁ x + h₂.toEReal x) :=
    isProperExtendedRealFunction_addRealLift hh₁_proper
  simpa using
    (biconjugate_function_eq_self_of_proper_closed_convex
      (fun x ↦ h₁ x + h₂.toEReal x) hsum_proper hsum_closed hsum_convex).symm

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An everywhere finite infimal convolution is proper. -/
private lemma infimalConvolution_isProper_of_realValued
    (f ω : E → EReal) (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    IsProperExtendedRealFunction (f □ ω) := by
  -- Normalize the everywhere-finite hypothesis into the owner properness fields.
  refine ⟨?_, ?_⟩
  · intro x
    rcases h_infimal_real x with ⟨r, hr⟩
    rw [hr]
    exact EReal.coe_ne_bot r
  · rcases h_infimal_real 0 with ⟨r, hr⟩
    refine ⟨0, ?_⟩
    rw [mem_effective_domain, hr]
    exact EReal.coe_lt_top r

/-- For proper lower-semicontinuous convex extended-real functions whose infimal
convolution is everywhere finite, the convolution equals the Fenchel conjugate of
the sum of the conjugates, pulled back by the bidual equivalence `Module.evalEquiv ℝ E`. -/
theorem infimal_convolution.eq_conjugate_sum
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    (infimal_convolution f ω : E → EReal) =
      conjugate_function (conjugate_function f + conjugate_function ω) ∘ Module.evalEquiv ℝ E := by
  let _ := hf_closed
  let _ := hω_closed
  -- Identify the everywhere finite convex infimal convolution with its biconjugate.
  have h_infimal_convex : is_convex_function (f □ ω) := by
    exact
      infimal_convolution.isConvex_of_ne_bot
        f ω hf_convex hω_convex hf_proper.ne_bot hω_proper.ne_bot
  have h_infimal_closed : LowerSemicontinuous (f □ ω) := by
    exact
      lowerSemicontinuous_of_isConvex_realValued
        (f □ ω) h_infimal_convex h_infimal_real
  have h_infimal_proper : IsProperExtendedRealFunction (f □ ω) := by
    exact infimalConvolution_isProper_of_realValued f ω h_infimal_real
  have h_infimal_biconjugate : (f □ ω) = biconjugate_function (f □ ω) := by
    simpa using
      (biconjugate_function_eq_self_of_proper_closed_convex
        (f □ ω) h_infimal_proper h_infimal_closed h_infimal_convex).symm
  -- Replace the inner conjugate of the biconjugate using the conjugacy rule for infimal convolution.
  calc
    (f □ ω) = biconjugate_function (f □ ω) := h_infimal_biconjugate
    _ =
        conjugate_function
          (conjugate_function f + conjugate_function ω)
          ∘ Module.evalEquiv ℝ E := by
            ext x
            rw [biconjugate_function]
            rw [conjugate_function_infimal_convolution_eq_add_of_proper
              f ω hf_proper hω_proper]
            simp [Function.comp]

/-- For proper lower-semicontinuous convex extended-real functions with everywhere
finite infimal convolution, the value at `x` is the conjugate of the sum of their
Fenchel conjugates evaluated at `Module.Dual.eval ℝ E x`. -/
theorem infimal_convolution.eq_conjugate_sum_apply
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) (x : E) :
    (f □ ω) x =
      conjugate_function
        (conjugate_function f + conjugate_function ω)
        (Module.Dual.eval ℝ E x) := by
  simpa using congrArg (fun h : E → EReal ↦ h x)
    (infimal_convolution.eq_conjugate_sum
      f ω hf_proper hω_proper hf_closed hω_closed hf_convex hω_convex h_infimal_real)

end
