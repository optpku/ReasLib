/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import ReasLib.Analysis.Convex.SmoothInterpolation.Strong

/-!
# Smooth realization of strictly supported cycle data

A finite family of cycle points and prescribed normals with strict support
inequalities can be interpolated by a strongly convex, continuously
differentiable function with a Lipschitz derivative. The function has value
and derivative zero at the origin and takes a common positive value at the
cycle points, where the prescribed normals give supporting affine functions.
Half the minimum pairing of a normal with its own point provides the common value.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace ConsensusADMM.SmoothRealization

variable {N : ℕ} {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth realization certificate for a finite strictly supported family. -/
structure Interpolates (p n : ZMod N → E) (f : E → ℝ) where
  modulus : ℝ
  level : ℝ
  constant : NNReal
  modulus_pos : 0 < modulus
  level_pos : 0 < level
  stronglyConvex : StrongConvexOn univ modulus f
  contDiff : ContDiff ℝ 1 f
  lipschitz : LipschitzWith constant (fderiv ℝ f)
  zero : f 0 = 0
  derivative_zero : HasFDerivAt f (0 : E →L[ℝ] ℝ) 0
  lower : ∀ x, modulus / 2 * ‖x‖ ^ 2 ≤ f x
  values : ∀ i, f (p i) = level
  supports : ∀ i x, f (p i) + ⟪n i, x - p i⟫ ≤ f x

/-- Package a strongly convex interpolation certificate with constant positive prescribed
value, keeping its modulus and derivative Lipschitz constant. -/
def Interpolates.ofStrongInterpolation {p n : ZMod N → E} {f : E → ℝ}
    {μ a : ℝ} {L : NNReal}
    (h : SmoothInterpolation.StrongInterpolation p n (fun _ ↦ a) f μ L)
    (ha : 0 < a) : Interpolates p n f where
  modulus := μ
  level := a
  constant := L
  modulus_pos := h.positive
  level_pos := ha
  stronglyConvex := h.stronglyConvex
  contDiff := h.contDiff
  lipschitz := h.lipschitz
  zero := h.zero
  derivative_zero := h.origin_derivative
  lower := h.lower
  values := h.values
  supports := h.supports

variable [NeZero N] [FiniteDimensional ℝ E]

/-- Taking half the minimum self-product gives a common positive interpolation
level without assuming any cyclic orthogonal symmetry. -/
theorem exists_interpolates (p n : ZMod N → E)
    (supports : ProjectionCycle.StrictNonselfSupports p n) :
    ∃ f : E → ℝ, Nonempty (Interpolates p n f) := by
  classical
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i : ZMod N ↦ ⟪n i, p i⟫) Finset.univ_nonempty
  let a : ℝ := ⟪n i₀, p i₀⟫ / 2
  have ha : 0 < a := half_pos (supports i₀).1
  have hab (i : ZMod N) : a < ⟪n i, p i⟫ :=
    (half_lt_self (supports i₀).1).trans_le (hmin i (Finset.mem_univ i))
  let z : Option (ZMod N) → E := Option.elim' 0 p
  let q : Option (ZMod N) → E := Option.elim' 0 n
  let φ : Option (ZMod N) → ℝ := Option.elim' 0 (fun _ ↦ a)
  have hstrict (i j : Option (ZMod N)) (hij : i ≠ j) :
      0 < φ i - φ j - ⟪q j, z i - z j⟫ := by
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        simp only [φ, q, z, Option.elim', zero_sub, inner_neg_right]
        linarith [hab j]
    | some i =>
      cases j with
      | none =>
        simpa only [φ, q, z, Option.elim', sub_zero, inner_zero_left] using ha
      | some j =>
        have hs := (supports j).2 i (fun h ↦ hij (congrArg some h))
        simp only [φ, q, z, Option.elim', sub_self, zero_sub, inner_sub_right]
        simp only [inner_sub_right] at hs
        linarith
  obtain ⟨f, μ, L, hf⟩ := SmoothInterpolation.exists_strongInterpolation z q φ none
    rfl rfl rfl hstrict
  exact ⟨f, ⟨Interpolates.ofStrongInterpolation (hf.reindex Option.some) ha⟩⟩

end ConsensusADMM.SmoothRealization
