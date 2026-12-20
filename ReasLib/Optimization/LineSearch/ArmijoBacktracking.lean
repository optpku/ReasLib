/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Backtracking
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Armijo backtracking line search

Armijo backtracking accepts a step when the objective lies below the
sufficient-decrease bound from the initial directional derivative. With
recorded shrink factors, the search starts at one and accepts the first
trial that passes. The geometric version uses trial lengths `τ β^m` and
characterizes the selected exponent as the least one that satisfies the
Armijo inequality.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

section Armijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Armijo sufficient-decrease test along the search ray from `x` in direction `d`. -/
@[expose]
def armijoBacktrackingAccepts (f : E → ℝ) (ρ : ℝ) (x g d : E) (α : ℝ) : Prop :=
  f (x + α • d) ≤ f (x + (0 : ℝ) • d) + ρ * α * inner ℝ g d

/-- Unfolding `armijoBacktrackingAccepts` recovers the explicit Armijo inequality at
`x + α • d`. -/
theorem armijoBacktrackingAccepts_iff
    (f : E → ℝ) (ρ : ℝ) (x g d : E) (α : ℝ) :
    armijoBacktrackingAccepts f ρ x g d α ↔
      f (x + α • d) ≤ f x + ρ * α * inner ℝ g d := by
  simp [armijoBacktrackingAccepts]

/-- A successful backtracking Armijo step uses parameters
`ρ ∈ (0, 1 / 2)` and `0 < l < u < 1`, starts from `α = 1`, multiplies by recorded shrink
factors `ω ∈ [l, u]`, accepts the final recorded trial, and rejects every earlier recorded
trial. -/
structure IsBacktrackingArmijoLineSearchStep
    (f : E → ℝ) (xk gk dk : E) (ρ l u : ℝ) (ωs : List ℝ) : Prop where
  rho_mem : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)
  l_pos : 0 < l
  l_lt_u : l < u
  u_lt_one : u < 1
  shrinkFactors_mem : ∀ ω ∈ ωs, ω ∈ Set.Icc l u
  accepted :
    armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs ωs.length)
  rejectedBefore :
    ∀ n < ωs.length,
      ¬ armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs n)

/-- Certifies a finite Armijo trace from its parameter and shrink-factor bounds,
acceptance at the final trial, and rejection at every earlier trial. -/
def IsBacktrackingArmijoLineSearchStep.of_accepts_rejects
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ))
    (hl : 0 < l) (hlu : l < u) (hu : u < 1)
    (hωs : ∀ ω ∈ ωs, ω ∈ Set.Icc l u)
    (hAccepted :
      armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs ωs.length))
    (hRejected :
      ∀ n < ωs.length,
        ¬ armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs n)) :
    IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs :=
  { rho_mem := hρ
    l_pos := hl
    l_lt_u := hlu
    u_lt_one := hu
    shrinkFactors_mem := hωs
    accepted := hAccepted
    rejectedBefore := hRejected }

/-- A backtracking Armijo witness is proposition-valued, hence subsingleton. -/
theorem IsBacktrackingArmijoLineSearchStep.subsingleton
    (f : E → ℝ) (xk gk dk : E) (ρ l u : ℝ) (ωs : List ℝ) :
    Subsingleton (IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) := inferInstance

/-- Expanding `IsBacktrackingArmijoLineSearchStep` gives the Armijo parameter bounds,
the shrink-factor constraints, and the accepted/rejected finite Armijo trace. -/
theorem isBacktrackingArmijoLineSearchStep_iff
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ} :
    IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs ↔
      ρ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) ∧
        0 < l ∧
        l < u ∧
        u < 1 ∧
        (∀ ω ∈ ωs, ω ∈ Set.Icc l u) ∧
        armijoBacktrackingAccepts f ρ xk gk dk
          (backtrackingArmijoStepSizes l ωs ωs.length) ∧
        ∀ n < ωs.length,
          ¬ armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs n) := by
  constructor
  · intro h
    exact
      ⟨h.rho_mem, h.l_pos, h.l_lt_u, h.u_lt_one, h.shrinkFactors_mem, h.accepted,
        h.rejectedBefore⟩
  · rintro ⟨hρ, hl, hlu, hu, hωs, hAccepted, hRejected⟩
    exact
      IsBacktrackingArmijoLineSearchStep.of_accepts_rejects hρ hl hlu hu hωs hAccepted hRejected

namespace IsBacktrackingArmijoLineSearchStep

/-- A successful Armijo trace induces a trial sequence that starts at one, stays positive,
and strictly decreases. -/
theorem toIsBacktrackingStepSequence
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ}
    (h : IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) :
    IsBacktrackingStepSequence (backtrackingArmijoStepSizes l ωs) :=
  isBacktrackingStepSequence_backtrackingArmijoStepSizes
    h.l_pos h.l_lt_u h.u_lt_one h.shrinkFactors_mem

/-- A successful finite Armijo trace gives a backtracking step with the trace length as
the first accepted index in the induced trial sequence. -/
theorem toIsBacktrackingLineSearchStep
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ}
    (h : IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) :
    IsBacktrackingLineSearchStep
      (fun α _ ↦ armijoBacktrackingAccepts f ρ xk gk dk α)
      xk
      dk
      (backtrackingArmijoStepSizes l ωs)
      ωs.length := by
  refine (isBacktrackingLineSearchStep_iff_accepts_rejects _ _ _ _ _).2 ?_
  exact ⟨h.toIsBacktrackingStepSequence, h.accepted, h.rejectedBefore⟩

/-- The accepted Armijo trial is positive. -/
theorem acceptedStep_pos
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ}
    (h : IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) :
    0 < backtrackingArmijoStepSizes l ωs ωs.length :=
  backtrackingArmijoStepSizes_pos h.l_pos h.shrinkFactors_mem ωs.length

/-- The accepted trial satisfies the Armijo sufficient-decrease inequality. -/
theorem accepts
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ}
    (h : IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) :
    armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs ωs.length) :=
  h.accepted

/-- Every earlier recorded trial step fails the Armijo sufficient-decrease test. -/
theorem not_accepts_of_lt
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ} {n : ℕ}
    (h : IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs)
    (hn : n < ωs.length) :
    ¬ armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs n) :=
  h.rejectedBefore n hn

/-- The accepted Armijo trial is the least accepted index in the induced step sequence. -/
theorem isLeastAcceptedIndex
    {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ}
    (h : IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) :
    IsLeast
      {m : ℕ | armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs m)}
      ωs.length := by
  simpa using h.toIsBacktrackingLineSearchStep.isLeastAcceptedIndex

end IsBacktrackingArmijoLineSearchStep

end Armijo

section TrialPoint

variable {E : Type} [Add E] [SMul ℝ E]

namespace IsBacktrackingArmijoLineSearchStep

/-- Evaluating the accepted trial point gives the update formula `xk + αk • dk`. -/
theorem acceptedTrialPoint_eq
    (xk dk : E) (l : ℝ) (ωs : List ℝ) :
    backtrackingTrialPoint xk dk (backtrackingArmijoStepSizes l ωs) ωs.length =
      xk + backtrackingArmijoStepSizes l ωs ωs.length • dk :=
  backtrackingTrialPoint_apply xk dk (backtrackingArmijoStepSizes l ωs) ωs.length

end IsBacktrackingArmijoLineSearchStep

end TrialPoint

/-- The admissible Armijo backtracking parameters satisfy `0 < β < 1`,
`0 < ρ < 1 / 2`, and `0 < τ`. -/
class ArmijoParameters (β ρ τ : ℝ) : Prop where
  beta_pos : 0 < β
  beta_lt_one : β < 1
  rho_pos : 0 < ρ
  rho_lt_half : ρ < (1 / 2 : ℝ)
  tau_pos : 0 < τ

/-- Armijo parameter data is proposition-valued, hence subsingleton. -/
theorem ArmijoParameters.subsingleton (β ρ τ : ℝ) :
    Subsingleton (ArmijoParameters β ρ τ) := inferInstance

/-- Expanding `ArmijoParameters` gives the interval constraints on `β`, `ρ`, and `τ`. -/
theorem armijoParameters_iff {β ρ τ : ℝ} :
    ArmijoParameters β ρ τ ↔
      0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ < (1 / 2 : ℝ) ∧ 0 < τ := by
  constructor
  · intro h
    exact ⟨h.beta_pos, h.beta_lt_one, h.rho_pos, h.rho_lt_half, h.tau_pos⟩
  · rintro ⟨hβ_pos, hβ_lt_one, hρ_pos, hρ_lt_half, hτ_pos⟩
    exact ⟨hβ_pos, hβ_lt_one, hρ_pos, hρ_lt_half, hτ_pos⟩

namespace ArmijoParameters

/-- The exact bounds on the shrink factor, decrease parameter, and initial trial size
give admissible Armijo parameters. -/
instance ofFact {β ρ τ : ℝ}
    [Fact (0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ < (1 / 2 : ℝ) ∧ 0 < τ)] :
    ArmijoParameters β ρ τ :=
  armijoParameters_iff.mpr Fact.out

/-- The geometric trial sequence `m ↦ β ^ m` attached to admissible Armijo parameters is a
canonical backtracking step sequence. -/
theorem geometricStepSequence {β ρ τ : ℝ} (h : ArmijoParameters β ρ τ) :
    IsBacktrackingStepSequence (fun m ↦ β ^ m) :=
  (LineSearch.isBacktrackingStepSequence_pow_iff β).2 ⟨h.beta_pos, h.beta_lt_one⟩

end ArmijoParameters

section GeometricArmijo

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Armijo sufficient-decrease test at the backtracking exponent `m`, viewed through
the canonical Armijo acceptance predicate on the geometric step size `(β ^ m) * τ`. -/
@[expose]
def armijoAcceptsAtExponent
    (f : E → ℝ) (xk dk gk : E) (β ρ τ : ℝ) (m : ℕ) : Prop :=
  armijoBacktrackingAccepts f ρ xk gk (τ • dk) (β ^ m)

/-- `armijoAcceptsAtExponent` is the exponent-indexed view of
`armijoBacktrackingAccepts` on the scaled direction `τ • dk`. -/
theorem armijoAcceptsAtExponent_iff_armijoBacktrackingAccepts
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {m : ℕ} :
    armijoAcceptsAtExponent f xk dk gk β ρ τ m ↔
      armijoBacktrackingAccepts f ρ xk gk (τ • dk) (β ^ m) :=
  Iff.rfl

/-- Unfolding `armijoAcceptsAtExponent` recovers the Armijo sufficient-decrease
inequality at the geometric trial step `(β ^ m) * τ`. -/
theorem armijoAcceptsAtExponent_iff
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {m : ℕ} :
    armijoAcceptsAtExponent f xk dk gk β ρ τ m ↔
      f xk - f (xk + ((β ^ m) * τ) • dk) ≥
        -(ρ * (β ^ m) * τ * inner ℝ gk dk) := by
  rw [armijoAcceptsAtExponent_iff_armijoBacktrackingAccepts, armijoBacktrackingAccepts_iff]
  constructor
  · intro h
    have h' :
        f (xk + ((β ^ m) * τ) • dk) ≤ f xk + ρ * (β ^ m) * τ * inner ℝ gk dk := by
      simpa [smul_smul, inner_smul_right, mul_assoc, mul_left_comm, mul_comm] using h
    linarith
  · intro h
    have h' :
        f (xk + ((β ^ m) * τ) • dk) ≤ f xk + ρ * (β ^ m) * τ * inner ℝ gk dk := by
      linarith
    simpa [smul_smul, inner_smul_right, mul_assoc, mul_left_comm, mul_comm] using h'

/-- An Armijo backtracking index `mk` has admissible parameters
`β ∈ (0, 1)`, `ρ ∈ (0, 1 / 2)`, and `τ > 0`. It is the first accepted trial of the
sequence `m ↦ β ^ m` along the scaled direction `τ • dk`. The accepted step size
along `dk` is `(β ^ mk) * τ`. -/
structure IsArmijoIndex
    (f : E → ℝ) (xk dk gk : E) (β ρ τ : ℝ) (mk : ℕ) : Prop extends
    ArmijoParameters β ρ τ,
    IsBacktrackingLineSearchStep
      (fun α _ ↦ armijoBacktrackingAccepts f ρ xk gk (τ • dk) α)
      xk (τ • dk) (fun m ↦ β ^ m) mk

/-- An Armijo index witness is proposition-valued, hence subsingleton. -/
theorem IsArmijoIndex.subsingleton
    (f : E → ℝ) (xk dk gk : E) (β ρ τ : ℝ) (mk : ℕ) :
    Subsingleton (IsArmijoIndex f xk dk gk β ρ τ mk) := inferInstance

/-- Expanding `IsArmijoIndex` gives the admissible Armijo parameters together with the
first accepted backtracking step for the Armijo test on the geometric trial sequence. -/
theorem isArmijoIndex_iff
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ} :
    IsArmijoIndex f xk dk gk β ρ τ mk ↔
      ArmijoParameters β ρ τ ∧
        IsBacktrackingLineSearchStep
          (fun α _ ↦ armijoBacktrackingAccepts f ρ xk gk (τ • dk) α)
          xk (τ • dk) (fun m ↦ β ^ m) mk := by
  constructor
  · intro h
    exact ⟨h.toArmijoParameters, h.toIsBacktrackingLineSearchStep⟩
  · rintro ⟨hParameters, hStep⟩
    exact { toArmijoParameters := hParameters, toIsBacktrackingLineSearchStep := hStep }

namespace IsArmijoIndex

/-- The least Armijo backtracking index `mk` satisfies the Armijo sufficient-decrease test. -/
theorem accepts
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ}
    (h : IsArmijoIndex f xk dk gk β ρ τ mk) :
    armijoAcceptsAtExponent f xk dk gk β ρ τ mk := by
  simpa [armijoAcceptsAtExponent] using h.toIsBacktrackingLineSearchStep.accepts

/-- No earlier exponent than `mk` satisfies the Armijo sufficient-decrease test. -/
theorem not_accepts_of_lt
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk m : ℕ}
    (h : IsArmijoIndex f xk dk gk β ρ τ mk) (hm : m < mk) :
    ¬ armijoAcceptsAtExponent f xk dk gk β ρ τ m := by
  simpa [armijoAcceptsAtExponent] using h.toIsBacktrackingLineSearchStep.not_accepts_of_lt hm

/-- Any accepted Armijo exponent is at least the least Armijo index. -/
theorem le_of_accepts
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk m : ℕ}
    (h : IsArmijoIndex f xk dk gk β ρ τ mk)
    (hm : armijoAcceptsAtExponent f xk dk gk β ρ τ m) :
    mk ≤ m :=
  h.toIsBacktrackingLineSearchStep.le_of_accepts (by simpa [armijoAcceptsAtExponent] using hm)

/-- The exponent certified by an Armijo backtracking index is the least accepted exponent. -/
theorem isLeastAcceptedExponent
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ}
    (h : IsArmijoIndex f xk dk gk β ρ τ mk) :
    IsLeast {m : ℕ | armijoAcceptsAtExponent f xk dk gk β ρ τ m} mk := by
  simpa [armijoAcceptsAtExponent] using h.toIsBacktrackingLineSearchStep.isLeastAcceptedIndex

/-- Admissible parameters and a least accepted exponent certify a geometric Armijo
backtracking index. -/
def of_isLeastAcceptedExponent
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ}
    (hParameters : ArmijoParameters β ρ τ)
    (hLeast : IsLeast {m : ℕ | armijoAcceptsAtExponent f xk dk gk β ρ τ m} mk) :
    IsArmijoIndex f xk dk gk β ρ τ mk := by
  refine
    { toArmijoParameters := hParameters
      toIsBacktrackingLineSearchStep := ?_ }
  refine (isBacktrackingLineSearchStep_iff _ _ _ _ _).2 ?_
  exact ⟨hParameters.geometricStepSequence, by simpa [armijoAcceptsAtExponent] using hLeast⟩

end IsArmijoIndex

/-- A geometric Armijo backtracking index is characterized by admissible parameters
and the least exponent passing the Armijo sufficient-decrease test. -/
theorem isArmijoIndex_iff_isLeastAcceptedExponent
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ} :
    IsArmijoIndex f xk dk gk β ρ τ mk ↔
      ArmijoParameters β ρ τ ∧
        IsLeast {m : ℕ | armijoAcceptsAtExponent f xk dk gk β ρ τ m} mk := by
  constructor
  · intro h
    exact ⟨h.toArmijoParameters, h.isLeastAcceptedExponent⟩
  · rintro ⟨hParameters, hLeast⟩
    exact IsArmijoIndex.of_isLeastAcceptedExponent hParameters hLeast

end GeometricArmijo

/-- For a real objective `f` and scalar slope `g`, the unit-direction Armijo test at
exponent `m` compares the objective decrease at `x + (β ^ m) * τ` with the scalar bound. -/
theorem armijoAcceptsAtExponent_unitDirection_iff
    {f : ℝ → ℝ} {x g β ρ τ : ℝ} {m : ℕ} :
    armijoAcceptsAtExponent f x (1 : ℝ) g β ρ τ m ↔
      f x - f (x + (β ^ m) * τ) ≥ -(ρ * (β ^ m) * τ * g) := by
  simpa only [smul_eq_mul, mul_one, Real.inner_apply] using
    (armijoAcceptsAtExponent_iff (f := f) (xk := x) (dk := (1 : ℝ))
      (gk := g) (β := β) (ρ := ρ) (τ := τ) (m := m))

/-- A unit-direction Armijo index for a real objective satisfies the Armijo parameter bounds
and is the least exponent whose scalar trial step meets the sufficient-decrease inequality. -/
theorem isArmijoIndex_unitDirection_iff_isLeastAcceptedExponent
    {f : ℝ → ℝ} {x g β ρ τ : ℝ} {mk : ℕ} :
    IsArmijoIndex f x (1 : ℝ) g β ρ τ mk ↔
      ArmijoParameters β ρ τ ∧
        IsLeast {m : ℕ | f x - f (x + (β ^ m) * τ) ≥ -(ρ * (β ^ m) * τ * g)} mk := by
  rw [isArmijoIndex_iff_isLeastAcceptedExponent]
  simp only [armijoAcceptsAtExponent_unitDirection_iff]
