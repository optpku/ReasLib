/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Convex.GammaZero

/-!
# Convex series of inner-product coordinates

Given vectors `e i` in a real Hilbert space and scalar functions `φ i`
minimized at zero with value zero, `ERealFunction.innerProductSeriesFunction`
sums the values of `φ i` at the inner products with `e i`. For an infinite
index type the sum is the supremum of the finite partial sums. If each scalar
function is proper, lower semicontinuous, and convex, the resulting function
has those properties and takes value zero at the origin.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open scoped InnerProductSpace

universe u v

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v}

/-- The coordinate sum is strictly above `⊥` when each `φ i` attains its minimum value `0` at `0`. -/
theorem innerProductFamilySum_mem_Ioi_bot
    (e : I → H) (φ : I → ℝ → Set.Ioi (⊥ : EReal))
    (hφ_zero : ∀ i, (φ i 0 : EReal) = 0)
    (hφ_nonneg : ∀ i t, (φ i 0 : EReal) ≤ (φ i t : EReal))
    (x : H) :
    familySum (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal)) x ∈ Set.Ioi (⊥ : EReal) := by
  refine lt_of_lt_of_le EReal.bot_lt_zero (familySum_nonneg _ x ?_)
  intro i
  simpa only [hφ_zero i] using hφ_nonneg i ⟪x, e i⟫_ℝ

/-- The `]-∞,+∞]`-valued function obtained by summing the coordinate functions
`x ↦ φ i ⟪x, e i⟫_ℝ`, where each `φ i` attains its minimum value `0` at `0`.
For a finite index type this is the full sum, and for an infinite index type it is the
supremum of the nonempty finite partial sums. -/
noncomputable def innerProductSeriesFunction
    (e : I → H) (φ : I → ℝ → Set.Ioi (⊥ : EReal))
    (hφ_zero : ∀ i, (φ i 0 : EReal) = 0)
    (hφ_nonneg : ∀ i t, (φ i 0 : EReal) ≤ (φ i t : EReal)) :
    H → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    ⟨familySum (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal)) x,
      innerProductFamilySum_mem_Ioi_bot e φ hφ_zero hφ_nonneg x⟩

/-- Coercing `innerProductSeriesFunction` to `EReal` recovers the family sum of the coordinate
values. -/
@[simp] theorem innerProductSeriesFunction_apply
    (e : I → H) (φ : I → ℝ → Set.Ioi (⊥ : EReal))
    (hφ_zero : ∀ i, (φ i 0 : EReal) = 0)
    (hφ_nonneg : ∀ i t, (φ i 0 : EReal) ≤ (φ i t : EReal))
    (x : H) :
    (innerProductSeriesFunction e φ hφ_zero hφ_nonneg x : EReal) =
      familySum (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal)) x := rfl

/-- If all `φ i` belong to `Γ₀(ℝ)`, each coordinate function `x ↦ φ i ⟪x, e i⟫_ℝ`
belongs to `gamma H` by precomposition with a continuous linear functional. -/
theorem innerProductCoordinate_mem_gamma
    (e : I → H) (φ : I → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ)) (i : I) :
    (fun x : H ↦ (φ i ⟪x, e i⟫_ℝ : EReal)) ∈ gamma H := by
  have hbase : (φ i).asEReal ∈ gamma ℝ :=
    asEReal_mem_gamma_of_mem_gammaZero (hφ i)
  have hcomp : (φ i).asEReal ∘ InnerProductSpace.toDual ℝ H (e i) ∈ gamma H :=
    mem_gamma_comp_continuousLinearMap
      (φ i).asEReal (InnerProductSpace.toDual ℝ H (e i)) hbase
  have hfun :
      ((φ i).asEReal ∘ InnerProductSpace.toDual ℝ H (e i)) =
        (fun x : H ↦ (φ i ⟪x, e i⟫_ℝ : EReal)) := by
    ext x
    simp [Function.comp, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  -- Specialize the general composition lemma to the inner-product coordinate map.
  rw [hfun] at hcomp
  exact hcomp

/-- The coordinate sum takes the value `0` at the origin when each `φ i` has minimum value `0` there. -/
theorem innerProductSeriesFunction_zero
    (e : I → H) (φ : I → ℝ → Set.Ioi (⊥ : EReal))
    (hφ_zero : ∀ i, (φ i 0 : EReal) = 0)
    (hφ_nonneg : ∀ i t, (φ i 0 : EReal) ≤ (φ i t : EReal)) :
    (innerProductSeriesFunction e φ hφ_zero hφ_nonneg 0 : EReal) = 0 := by
  rw [innerProductSeriesFunction_apply]
  refine familySum_eq_zero _ 0 fun i ↦ ?_
  simpa only [inner_zero_left] using hφ_zero i

/-- If each `φ i` belongs to `Γ₀(ℝ)` and attains its minimum value `0` at `0`, the
function obtained by summing the coordinate values `φ i ⟪x, e i⟫_ℝ` belongs to `Γ₀(H)`.
Each coordinate is convex and lower semicontinuous by continuous linear precomposition,
and the origin lies in the effective domain of the nonnegative sum. -/
theorem innerProductSeriesFunction_mem_gammaZero
    (e : I → H) (φ : I → ℝ → Set.Ioi (⊥ : EReal))
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hφ_zero : ∀ i, (φ i 0 : EReal) = 0)
    (hφ_nonneg : ∀ i t, (φ i 0 : EReal) ≤ (φ i t : EReal)) :
    innerProductSeriesFunction e φ hφ_zero hφ_nonneg ∈ Γ₀(H) := by
  have hsum_gamma :
      familySum (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal)) ∈ gamma H := by
    -- Each coordinate term lies in `γ(H)`, and the family is pointwise nonnegative.
    refine familySum_mem_gamma
      (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal))
      (fun i ↦ innerProductCoordinate_mem_gamma e φ hφ i)
      (Or.inr ?_)
    intro i x
    simpa [hφ_zero i] using hφ_nonneg i ⟪x, e i⟫_ℝ
  have hsum_convex :
      IsConvex (familySum (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal))) :=
    (mem_gamma_iff _).mp hsum_gamma |>.1
  have hsum_lsc :
      LowerSemicontinuous (familySum (fun i y ↦ (φ i ⟪y, e i⟫_ℝ : EReal))) :=
    (mem_gamma_iff _).mp hsum_gamma |>.2
  rw [mem_gammaZero_iff]
  refine ⟨?_, ?_⟩
  · -- Lower semicontinuity is already part of the `gamma` conclusion.
    simpa [innerProductSeriesFunction_apply] using hsum_lsc
  · refine ⟨?_, subset_rfl, ?_⟩
    · -- The origin provides a concrete point of the effective domain.
      refine ⟨0, ?_⟩
      rw [mem_effectiveDomain_iff, innerProductSeriesFunction_zero e φ hφ_zero hφ_nonneg]
      exact EReal.coe_lt_top 0
    · intro x hx y hy a ha0 ha1
      -- Restrict the global Jensen inequality from `gamma` to the effective domain.
      simpa [innerProductSeriesFunction_apply] using
        hsum_convex (x := x) (y := y) (a := a) ha0.le ha1.le

end ERealFunction
