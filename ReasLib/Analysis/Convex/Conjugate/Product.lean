/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.InnerProduct
public import ReasLib.Analysis.InnerProductSpace.ProdL2
import all ReasLib.Analysis.InnerProductSpace.ProdL2

/-!
# Fenchel conjugation and transposition on product spaces

The conjugate on a product of two copies of a real inner product space uses
the sum of the component inner products. Swapping the coordinates commutes
with conjugation. A function is autoconjugate when its conjugate equals its
transpose. A proper autoconjugate function bounds the pairing of its two
arguments from below.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2nd ed., 2017), Chapter 13.
-/

@[expose] public section

open scoped InnerProductSpace

universe u v

namespace ERealFunction

variable {H : Type u}

/-- The transpose of a function on `H × H` swaps the two variables. -/
abbrev transpose {α : Type v} (F : H × H → α) : H × H → α :=
  F ∘ Prod.swap

scoped postfix:max "ᵀ" => ERealFunction.transpose

/-- Evaluating the transpose exchanges the two coordinates. -/
@[simp] theorem transpose_apply {α : Type v} (F : H × H → α) (u x : H) :
    Fᵀ (u, x) = F (x, u) :=
  rfl

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluating the Fenchel conjugate on the `ℓ²` product `H × H` splits the canonical pairing
into the two component inner products. -/
theorem conjugate_apply_pair (F : H × H → EReal) (u x : H) :
    @conjugate (H × H) (L2Prod.normedAddCommGroupToProd H H)
        (L2Prod.innerProductSpaceToProd H H) F (u, x) =
      ⨆ p : H × H, (((⟪u, p.1⟫_ℝ + ⟪x, p.2⟫_ℝ : ℝ) : EReal) - F p) := by
  change (⨆ p : H × H,
    ((⟪WithLp.toLp 2 p, WithLp.toLp 2 (u, x)⟫_ℝ : ℝ) : EReal) - F p) = _
  simp only [WithLp.prod_inner_apply]
  congr with p
  congr 1
  rw [real_inner_comm p.1 u, real_inner_comm p.2 x]

/-- On the `ℓ²` product of a real inner-product space with itself, Fenchel conjugation
commutes with swapping the two coordinates. -/
theorem transpose_conjugate (F : H × H → EReal) :
    (@conjugate (H × H) (L2Prod.normedAddCommGroupToProd H H)
      (L2Prod.innerProductSpaceToProd H H) F)ᵀ =
    @conjugate (H × H) (L2Prod.normedAddCommGroupToProd H H)
      (L2Prod.innerProductSpaceToProd H H) Fᵀ := by
  funext p
  rcases p with ⟨u, x⟩
  simp only [transpose_apply, conjugate_apply_pair]
  exact (Equiv.prodComm H H).iSup_congr fun ⟨a, b⟩ ↦ by
    simp [add_comm]

/-- An extended-real-valued function on `H × H` is autoconjugate when its Fenchel conjugate
for the canonical pairing on the `ℓ²` product equals its transpose. -/
def autoconjugate (F : H × H → EReal) : Prop :=
  @conjugate (H × H) (L2Prod.normedAddCommGroupToProd H H)
    (L2Prod.innerProductSpaceToProd H H) F = Fᵀ

/-- For an autoconjugate function on the `ℓ²` square of a real inner-product space,
its Fenchel conjugate at `(u, x)` equals the original value at `(x, u)`. -/
theorem conjugate_swap_eq_of_autoconjugate
    {F : H × H → EReal} (hauto : autoconjugate F) (x u : H) :
    @conjugate (H × H) (L2Prod.normedAddCommGroupToProd H H)
      (L2Prod.innerProductSpaceToProd H H) F (u, x) = F (x, u) := by
  exact (congrFun hauto (u, x)).trans (transpose_apply F u x)

/-- A proper autoconjugate function on the `ℓ²` square of a real inner-product space
dominates the canonical pairing `⟪x, u⟫` pointwise. -/
theorem pairing_le_autoconjugate
    {F : H × H → EReal} (hproper : IsProperExtendedRealFunction F)
    (hauto : autoconjugate F) (x u : H) :
    ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ F (x, u) := by
  by_cases htop : F (x, u) = ⊤
  · simp [htop]
  have hfinite := EReal.coe_toReal htop (hproper.ne_bot (x, u))
  have hfy := @fenchel_young_inequality (H × H) (L2Prod.normedAddCommGroupToProd H H)
    (L2Prod.innerProductSpaceToProd H H) F hproper (x, u) (u, x)
  rw [conjugate_swap_eq_of_autoconjugate hauto x u] at hfy
  change ((⟪WithLp.toLp 2 (x, u), WithLp.toLp 2 (u, x)⟫_ℝ : ℝ) : EReal) ≤
    F (x, u) + F (x, u) at hfy
  rw [WithLp.prod_inner_apply] at hfy
  have hreal : ⟪x, u⟫_ℝ + ⟪x, u⟫_ℝ ≤ (F (x, u)).toReal + (F (x, u)).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add (F (x, u)).toReal (F (x, u)).toReal, hfinite]
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, real_inner_comm u x] using hfy
  have htwo : 2 * ⟪x, u⟫_ℝ ≤ 2 * (F (x, u)).toReal := by
    simpa only [two_mul] using hreal
  have hle := le_of_mul_le_mul_left htwo (show (0 : ℝ) < 2 by norm_num)
  calc
    ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ ((F (x, u)).toReal : EReal) :=
      EReal.coe_le_coe_iff.mpr hle
    _ = F (x, u) := hfinite

/-- The Fenchel conjugate of a proper autoconjugate function on the `ℓ²` square of a real
inner-product space dominates the canonical pairing `⟪x, u⟫` pointwise. -/
theorem pairing_le_conjugate_of_autoconjugate
    {F : H × H → EReal} (hproper : IsProperExtendedRealFunction F)
    (hauto : autoconjugate F) (x u : H) :
    ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤
      @conjugate (H × H) (L2Prod.normedAddCommGroupToProd H H)
        (L2Prod.innerProductSpaceToProd H H) F (x, u) := by
  rw [conjugate_swap_eq_of_autoconjugate hauto u x, real_inner_comm u x]
  exact pairing_le_autoconjugate hproper hauto u x

end ERealFunction
