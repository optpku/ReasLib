/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.PNat.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.FieldSimp

/-!
# Continuous logarithms and normalized roots

The complex exponential covering gives a unique continuous logarithm of
a zero-free continuous function on a simply connected, locally
path-connected space once its value is fixed at a basepoint. On a
preconnected space, a continuous positive-integer root of `exp ∘ H`
normalized to be one at a basepoint where `H` vanishes is
`exp (H / n)` pointwise. The quotient of the two roots is continuous
with values in the finite set of roots of unity and hence is constant.
-/

public section

open scoped Topology

namespace Complex

/-- A continuous zero-free complex-valued function on a simply connected, locally
path-connected space has a unique continuous logarithm taking a prescribed value
at a basepoint, provided the exponential of that value agrees with the function
at the basepoint. -/
theorem existsUnique_continuous_log_lift {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {φ : X → ℂ}
    (hφc : Continuous φ) (hφne : ∀ x, φ x ≠ 0) (x₀ : X) (z₀ : ℂ)
    (h₀ : Complex.exp z₀ = φ x₀) :
    ∃! Ψ : C(X, ℂ), Ψ x₀ = z₀ ∧ ∀ x, Complex.exp (Ψ x) = φ x := by
  let f : C(X, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨φ x, hφne x⟩, hφc.subtype_mk _⟩
  have he : (⟨Complex.exp z₀, z₀.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f x₀ :=
    Subtype.ext h₀
  rcases Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀ z₀ he with
    ⟨Ψ, ⟨hΨ₀, hΨexp⟩, hΨuniq⟩
  refine ⟨Ψ, ⟨hΨ₀, ?_⟩, ?_⟩
  · intro x
    exact congrArg (fun z : {z : ℂ // z ≠ 0} ↦ z.val) (congr_fun hΨexp x)
  · rintro Ψ' ⟨hΨ'₀, hΨ'exp⟩
    apply hΨuniq
    refine ⟨hΨ'₀, ?_⟩
    funext x
    change (⟨Complex.exp (Ψ' x), (Ψ' x).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = f x
    exact Subtype.ext (hΨ'exp x)

/-- On a preconnected space, if continuous complex functions `F` and `H` satisfy
`F ^ n = exp ∘ H` for a positive integer `n`, then `F x = exp (H x / n)` everywhere,
provided `F x₀ = 1` and `H x₀ = 0` at a basepoint. -/
theorem eq_exp_div_of_pow_eq_exp {X : Type*} [TopologicalSpace X]
    (hX : IsPreconnected (Set.univ : Set X)) {n : ℕ+} {F H : X → ℂ}
    (hF : Continuous F) (hH : Continuous H) (x₀ : X)
    (hF₀ : F x₀ = 1) (hH₀ : H x₀ = 0)
    (hpow : ∀ x, Complex.exp (H x) = F x ^ (n : ℕ)) :
    ∀ x, F x = Complex.exp (H x / (n : ℂ)) := by
  intro x
  let T : Set ℂ := Set.range fun ζ : rootsOfUnity (n : ℕ) ℂ => ((ζ : Units ℂ) : ℂ)
  let q : X → ℂ := fun y ↦ F y / Complex.exp (H y / (n : ℂ))
  have hqcont : Continuous q :=
    hF.div (Complex.continuous_exp.comp (hH.div_const (n : ℂ))) (fun _ ↦ Complex.exp_ne_zero _)
  have hqmaps : Set.MapsTo q (Set.univ : Set X) T := by
    intro y hy
    refine ⟨rootsOfUnity.mkOfPowEq (q y) ?_, ?_⟩
    · -- Proof comment: the quotient has `n`th power `1`, so it lands among the `n`th roots of
      -- unity.
      calc
        (q y) ^ (n : ℕ) =
            F y ^ (n : ℕ) / (Complex.exp (H y / (n : ℂ))) ^ (n : ℕ) := by
              simp [q, div_pow]
        _ = Complex.exp (H y) / (Complex.exp (H y / (n : ℂ))) ^ (n : ℕ) := by
              rw [← hpow y]
        _ = Complex.exp (H y) / Complex.exp ((n : ℂ) * (H y / (n : ℂ))) := by
              rw [← Complex.exp_nat_mul]
        _ = Complex.exp (H y) / Complex.exp (H y) := by
              have hn0 : (n : ℂ) ≠ 0 := by
                exact_mod_cast (Nat.ne_of_gt n.pos)
              have hmul : (n : ℂ) * (H y / (n : ℂ)) = H y := by
                field_simp [hn0]
              rw [hmul]
        _ = 1 := by exact div_self (Complex.exp_ne_zero _)
    · simp [q]
  have hTdiscrete :
      IsDiscrete T := (Set.finite_range
        fun ζ : rootsOfUnity (n : ℕ) ℂ => ((ζ : Units ℂ) : ℂ)).isDiscrete
  -- The continuous quotient is constant because its range lies in a finite discrete set.
  have hconst : q x = q x₀ :=
    hX.constant_of_mapsTo hTdiscrete hqcont.continuousOn hqmaps (by simp) (by simp)
  have hqzero : q x₀ = 1 := by
    simp [q, hF₀, hH₀]
  -- Clearing the nonzero denominator recovers the root from the normalized lift.
  have hmul := (div_eq_iff (Complex.exp_ne_zero (H x / (n : ℂ)))).mp
    (show F x / Complex.exp (H x / (n : ℂ)) = 1 from hconst.trans hqzero)
  simpa only [one_mul] using hmul

end Complex
