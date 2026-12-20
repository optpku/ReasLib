/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
public import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Beta compatibility with self-concordant barriers

`IsBetaCompatibleWith` expresses a cone-order bound on the third directional
derivative of a map by its negated second directional derivative, scaled by
three times the compatibility parameter and the local Hessian norm of a
self-concordant barrier. Reversing the direction gives the corresponding
bound on the negated third derivative.

The module proves compatibility for constant maps when the cone contains
zero and establishes closure under positive scaling, addition, and positive
linear combinations.
-/

public section

namespace ConvexAnalysis

open ReasLib
open scoped HessianLocalNorm

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- A map `ξ : E₁ → E₂` is `β`-compatible with the barrier `F` relative to
the cone `K` when `Q₁` is convex with nonempty interior, `β ≥ 1`, `F` is a self-concordant
barrier on `interior Q₁`, `ξ` is three-times continuously differentiable on `interior Q₁`, and
for every `x ∈ interior Q₁` and every direction `h` the cone-order inequality is encoded as
membership of the difference in `K`. -/
structure IsBetaCompatibleWith
    (Q₁ : Set E₁) (K : ConvexCone ℝ E₂) (F : E₁ → ℝ) (β : NNReal) (ξ : E₁ → E₂) : Prop where
  /-- The domain set `Q₁` is convex. -/
  convex_domain : Convex ℝ Q₁
  /-- The domain set `Q₁` has nonempty interior. -/
  interior_nonempty : (interior Q₁).Nonempty
  /-- The compatibility parameter satisfies `β ≥ 1`. -/
  one_le_parameter : 1 ≤ β
  /-- The scalar function `F` is a self-concordant barrier on `interior Q₁` for some barrier
  parameter. -/
  selfConcordantBarrier :
    ∃ ν : NNReal, IsSelfConcordantBarrierOnWith (interior Q₁) ν F
  /-- The map `ξ` is three-times continuously differentiable on `interior Q₁`. -/
  contDiffOn : ContDiffOn ℝ 3 ξ (interior Q₁)
  /-- The third derivative of `ξ` is dominated by the negated second derivative scaled by the
  local Hessian norm of the barrier, in the cone order induced by `K`. -/
  compatibility_bound {x : E₁} (hx : x ∈ interior Q₁) (h : E₁) :
      (3 * (β : ℝ) * ‖h‖[F; x]) •
          (-secondDirectionalFDeriv ξ x h) -
        thirdDirectionalFDeriv ξ x h ∈ K

/-- On `interior Q₁`, a cone-order upper bound on the third directional derivative of `ξ`
by its negated second directional derivative scaled by `3 * β * ‖h‖[F; x]`, for every
direction `h`, is equivalent to the same bound on the negated third directional derivative. -/
theorem betaCompatibility_bound_sign_reversal_iff
    (Q₁ : Set E₁) (K : ConvexCone ℝ E₂) (F : E₁ → ℝ) (β : ℝ) (ξ : E₁ → E₂) :
    (∀ ⦃x : E₁⦄ (_ : x ∈ interior Q₁) (h : E₁),
      (3 * β * ‖h‖[F; x]) • (-secondDirectionalFDeriv ξ x h) -
        thirdDirectionalFDeriv ξ x h ∈ K) ↔
      ∀ ⦃x : E₁⦄ (_ : x ∈ interior Q₁) (h : E₁),
        (3 * β * ‖h‖[F; x]) • (-secondDirectionalFDeriv ξ x h) +
          thirdDirectionalFDeriv ξ x h ∈ K := by
  constructor <;> intro hbound x hx h <;>
    simpa only [sub_eq_add_neg, secondDirectionalFDeriv_neg, thirdDirectionalFDeriv_neg,
      hessianLocalNorm_neg, neg_neg] using hbound hx (-h)

namespace IsBetaCompatibleWith

variable {Q₁ : Set E₁} {K : ConvexCone ℝ E₂} {F : E₁ → ℝ} {β : NNReal}

/-- At every `x ∈ interior Q₁` and in every direction, a `β`-compatible map satisfies the
cone-order upper bound on the negated third directional derivative by the negated second
directional derivative scaled by three times `β` and the Hessian local norm of `F`. -/
theorem compatibility_bound_sign_reversal
    {ξ : E₁ → E₂} (hξ : IsBetaCompatibleWith Q₁ K F β ξ)
    {x : E₁} (hx : x ∈ interior Q₁) (h : E₁) :
    (3 * (β : ℝ) * ‖h‖[F; x]) • (-secondDirectionalFDeriv ξ x h) +
      thirdDirectionalFDeriv ξ x h ∈ K :=
  (betaCompatibility_bound_sign_reversal_iff Q₁ K F (β : ℝ) ξ).mp
    (fun {_} hx' h' ↦ hξ.compatibility_bound hx' h') hx h

/-- A constant map is `β`-compatible with a self-concordant barrier on the interior of a
convex set with nonempty interior if `1 ≤ β` and the cone contains zero. -/
def const (hQ : Convex ℝ Q₁) (hQint : (interior Q₁).Nonempty) (hβ : 1 ≤ β)
    (hF : ∃ ν : NNReal, IsSelfConcordantBarrierOnWith (interior Q₁) ν F)
    (hK : (0 : E₂) ∈ K) (c : E₂) :
    IsBetaCompatibleWith Q₁ K F β (fun _ : E₁ ↦ c) where
  convex_domain := hQ
  interior_nonempty := hQint
  one_le_parameter := hβ
  selfConcordantBarrier := hF
  contDiffOn := contDiffOn_const
  compatibility_bound := by
    intro x hx h
    unfold secondDirectionalFDeriv thirdDirectionalFDeriv
    rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E₁) (n := 2) (by decide) c,
      iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E₁) (n := 3) (by decide) c]
    simpa using hK

/-- If a `β`-compatible map exists, the cone contains zero by the compatibility bound at
the zero direction. -/
private lemma zero_mem
    {ξ : E₁ → E₂} (hξ : IsBetaCompatibleWith Q₁ K F β ξ) :
    (0 : E₂) ∈ K := by
  -- Evaluate the compatibility bound at the zero direction to force the zero vector into `K`.
  rcases hξ.interior_nonempty with ⟨x, hx⟩
  have hD2 : secondDirectionalFDeriv ξ x (0 : E₁) = 0 := by
    simpa [secondDirectionalFDeriv] using
      (iteratedFDeriv ℝ 2 ξ x).map_coord_zero (m := fun _ ↦ 0) (0 : Fin 2) rfl
  have hD3 : thirdDirectionalFDeriv ξ x (0 : E₁) = 0 := by
    simpa [thirdDirectionalFDeriv] using
      (iteratedFDeriv ℝ 3 ξ x).map_coord_zero (m := fun _ ↦ 0) (0 : Fin 3) rfl
  simpa [hD2, hD3] using
    hξ.compatibility_bound hx (0 : E₁)

-- Proof sketch: scaling a `β`-compatible map by a bundled nonnegative scalar preserves convexity
-- and differentiability data, and multiplies both derivative terms in the compatibility
-- inequality by the same nonnegative factor. For `α > 0` this is the cone-owner closure
-- `K.smul_mem`; for `α = 0` the rescaled map is the zero map, whose compatibility expression is
-- the zero vector.
/-- `NNReal`-scalar multiples of a `β`-compatible map are again `β`-compatible with the same
barrier. -/
theorem smul
    {ξ : E₁ → E₂} (hξ : IsBetaCompatibleWith Q₁ K F β ξ)
    (α : NNReal) :
    IsBetaCompatibleWith Q₁ K F β (α • ξ) := by
  rw [NNReal.smul_def]
  refine
    { convex_domain := hξ.convex_domain
      interior_nonempty := hξ.interior_nonempty
      one_le_parameter := hξ.one_le_parameter
      selfConcordantBarrier := hξ.selfConcordantBarrier
      contDiffOn := ?_
      compatibility_bound := ?_ }
  · -- Constant scaling preserves `C³` regularity on the interior.
    exact hξ.contDiffOn.const_smul (α : ℝ)
  · -- Split into the positive and zero scalar cases, then close by cone stability.
    intro x hx h
    have hξx : ContDiffAt ℝ 3 ξ x :=
      hξ.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)
    have hξx₂ : ContDiffAt ℝ 2 ξ x := hξx.of_le (by norm_num)
    have hscaled :
        (3 * (β : ℝ) * hessianLocalNorm F x h) •
            (-secondDirectionalFDeriv ((α : ℝ) • ξ) x h) -
          thirdDirectionalFDeriv ((α : ℝ) • ξ) x h =
          (α : ℝ) •
            ((3 * (β : ℝ) * hessianLocalNorm F x h) •
                (-secondDirectionalFDeriv ξ x h) -
              thirdDirectionalFDeriv ξ x h) := by
      simp only [secondDirectionalFDeriv, thirdDirectionalFDeriv,
        iteratedFDeriv_const_smul_apply hξx₂, iteratedFDeriv_const_smul_apply hξx,
        smul_apply, sub_eq_add_neg, smul_add, smul_neg,
        smul_smul, mul_comm]
    rcases lt_or_eq_of_le α.2 with hα | hα
    · rw [hscaled]
      exact K.smul_mem hα (hξ.compatibility_bound hx h)
    · rw [hscaled]
      have hα' : (α : ℝ) = 0 := hα.symm
      simpa [hα'] using (hξ.zero_mem : (0 : E₂) ∈ K)

-- Proof sketch: the sum of two `β`-compatible maps preserves the shared convexity, interior,
-- parameter, and barrier data, while linearity of iterated derivatives turns the compatibility
-- expression for `ξ₁ + ξ₂` into the sum of the two corresponding expressions. Closure of `K`
-- under addition then gives the result.
/-- The sum of two `β`-compatible maps is again `β`-compatible with the same barrier. -/
theorem add
    {ξ₁ ξ₂ : E₁ → E₂}
    (hξ₁ : IsBetaCompatibleWith Q₁ K F β ξ₁)
    (hξ₂ : IsBetaCompatibleWith Q₁ K F β ξ₂) :
    IsBetaCompatibleWith Q₁ K F β (ξ₁ + ξ₂) := by
  refine
    { convex_domain := hξ₁.convex_domain
      interior_nonempty := hξ₁.interior_nonempty
      one_le_parameter := hξ₁.one_le_parameter
      selfConcordantBarrier := hξ₁.selfConcordantBarrier
      contDiffOn := ?_
      compatibility_bound := ?_ }
  · -- Sum regularity is inherited from the two `C³` summands.
    exact hξ₁.contDiffOn.add hξ₂.contDiffOn
  · -- The compatibility expression distributes over addition, and `K` is additively closed.
    intro x hx h
    have hξ₁x : ContDiffAt ℝ 3 ξ₁ x :=
      hξ₁.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)
    have hξ₂x : ContDiffAt ℝ 3 ξ₂ x :=
      hξ₂.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)
    have hξ₁x₂ : ContDiffAt ℝ 2 ξ₁ x := hξ₁x.of_le (by norm_num)
    have hξ₂x₂ : ContDiffAt ℝ 2 ξ₂ x := hξ₂x.of_le (by norm_num)
    simpa only [secondDirectionalFDeriv, thirdDirectionalFDeriv,
      iteratedFDeriv_add_apply hξ₁x₂ hξ₂x₂, iteratedFDeriv_add_apply hξ₁x hξ₂x,
      add_apply, neg_add, sub_eq_add_neg, smul_add,
      add_comm, add_left_comm, add_assoc] using
      K.add_mem (hξ₁.compatibility_bound hx h) (hξ₂.compatibility_bound hx h)

-- Proof sketch: apply the owner-level closure lemmas `IsBetaCompatibleWith.smul` to the two
-- positive coefficients viewed as `NNReal`, then combine the two resulting hypotheses with
-- `IsBetaCompatibleWith.add`.
/-- Positive linear combinations of `β`-compatible functions are again
`β`-compatible with the same self-concordant barrier. -/
theorem pos_combination
    {ξ₁ ξ₂ : E₁ → E₂} {α₁ α₂ : ℝ}
    (hξ₁ : IsBetaCompatibleWith Q₁ K F β ξ₁)
    (hξ₂ : IsBetaCompatibleWith Q₁ K F β ξ₂)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsBetaCompatibleWith Q₁ K F β (α₁ • ξ₁ + α₂ • ξ₂) := by
  simpa only [NNReal.smul_def, NNReal.coe_mk] using
    (hξ₁.smul (NNReal.mk α₁ hα₁.le)).add (hξ₂.smul (NNReal.mk α₂ hα₂.le))

end IsBetaCompatibleWith

end ConvexAnalysis
