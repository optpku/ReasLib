/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import ReasLib.LinearAlgebra.TensorPower.Insertion.Slots

/-!
# Exterior-power relations from tensor-slot insertion

This leaf owns both the family-dependent presentation maps and the intrinsic
repeated-entry presentation of the exterior-power kernel.

@stack 00DP
-/

@[expose] public section

open scoped TensorProduct
open PiTensorProduct exteriorPower

universe u v w

namespace TensorPower.Insertion.Exterior

section Relations

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {I : Type w}

/-- Pure tensors with the same entry in two distinguished slots. -/
@[stacks 0H1C "repeated-entry tensor relations"]
def repeatSet (n : ℕ) : Set (⨂[R]^n M) :=
  {z | ∃ (p : Fin.StrictUpperTriangle n) (m : Fin (n - 2) → M) (x : M),
    z = tprod R (insert n p x x m)}

/-- The skew-symmetry relation map attached to a family of generators. -/
@[stacks 00DP "canonical exterior swap relation map"]
noncomputable def swapMap (n : ℕ) (x : I → M) :
    (Fin.StrictUpperTriangle n × I × I) → ⨂[R]^(n - 2) M →ₗ[R] ⨂[R]^n M
  | ⟨p, i₁, i₂⟩ =>
      twoSlotMap n p (x i₁) (x i₂) + twoSlotMap n p (x i₂) (x i₁)

/-- The repeated-entry relation map attached to a family of generators. -/
@[stacks 00DP "canonical exterior repeat relation map"]
noncomputable def repeatMap (n : ℕ) (x : I → M) :
    (Fin.StrictUpperTriangle n × I) → ⨂[R]^(n - 2) M →ₗ[R] ⨂[R]^n M
  | ⟨p, i⟩ => twoSlotMap n p (x i) (x i)

/-- The direct-sum source for the exterior relation map. -/
@[stacks 00DP "canonical exterior relation source"]
abbrev Source (R : Type u) (M : Type v) (n : ℕ) (I : Type w)
    [CommSemiring R] [AddCommMonoid M] [Module R M] :=
  (((Fin.StrictUpperTriangle n × I × I) →₀ ⨂[R]^(n - 2) M) ×
    ((Fin.StrictUpperTriangle n × I) →₀ ⨂[R]^(n - 2) M))

/-- The family-level exterior relation map. -/
@[stacks 00DP]
noncomputable def relationMap (n : ℕ) (x : I → M) :
    Source R M n I →ₗ[R] ⨂[R]^n M :=
  let swaps := Finsupp.lsum R (fun a ↦ swapMap n x a)
  let repeats := Finsupp.lsum R (fun a ↦ repeatMap n x a)
  swaps.comp (LinearMap.fst R _ _) + repeats.comp (LinearMap.snd R _ _)

/-- The exterior relation map on one skew-symmetry summand. -/
@[simp]
theorem relationMap_fst_single (n : ℕ) (x : I → M)
    (p : Fin.StrictUpperTriangle n) (i₁ i₂ : I) (z : ⨂[R]^(n - 2) M) :
    relationMap n x (Finsupp.single (p, i₁, i₂) z, 0) =
      twoSlotMap n p (x i₁) (x i₂) z +
        twoSlotMap n p (x i₂) (x i₁) z := by
  simp [relationMap, swapMap]

/-- The exterior relation map on one repeated-entry summand. -/
@[simp]
theorem relationMap_snd_single (n : ℕ) (x : I → M)
    (p : Fin.StrictUpperTriangle n) (i : I) (z : ⨂[R]^(n - 2) M) :
    relationMap n x (0, Finsupp.single (p, i) z) =
      twoSlotMap n p (x i) (x i) z := by
  simp [relationMap, repeatMap]

end Relations

section Kernel

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {I : Type w}

end Kernel

end TensorPower.Insertion.Exterior
