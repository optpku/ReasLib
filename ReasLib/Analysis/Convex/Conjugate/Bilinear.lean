/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import ReasLib.Analysis.Convex.ProperFunction

/-!
# Fenchel conjugation under a bilinear pairing

`fenchelConjugateBilin` takes the supremum of `p x y - f x` over `x`
for a real bilinear pairing `p` and an extended-real-valued function `f`.
Pointwise upper bounds on this supremum give affine minorants of `f`.
Conjugation reverses order and, for proper functions, the biconjugate lies
below the original function and the triconjugate equals the conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The (Fenchel–Legendre) conjugate of an `EReal`-valued function with respect to a bilinear
pairing `p`, defined as `sup_x (p x y - f x)`. -/
noncomputable def fenchelConjugateBilin {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) : F → EReal :=
  fun y => sSup (Set.range fun x => (p x y : EReal) - f x)

/-- At `y`, the Fenchel conjugate under the pairing `p` is the supremum over `x`
of the pairing value `p x y` minus `f x`. -/
theorem fenchelConjugateBilin_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) :
    fenchelConjugateBilin p f y = sSup (Set.range fun x => (p x y : EReal) - f x) :=
  rfl

/-- If the pairing with `d` is nonpositive on the effective domain of `f`, its
Fenchel conjugate under that pairing weakly decreases on translation by `d`. -/
theorem fenchelConjugateBilin_add_le_of_nonpos_on_domain {F : Type*}
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (d : F) (hd : ∀ x ∈ effective_domain f, p x d ≤ 0) (y : F) :
    fenchelConjugateBilin p f (y + d) ≤ fenchelConjugateBilin p f y := by
  rw [fenchelConjugateBilin_apply, fenchelConjugateBilin_apply]
  refine sSup_le ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ effective_domain f
  · have hreal : p x (y + d) ≤ p x y := by
      rw [map_add]
      exact add_le_of_nonpos_right (hd x hx)
    have hterm : (p x (y + d) : EReal) - f x ≤ (p x y : EReal) - f x :=
      EReal.sub_le_sub (EReal.coe_le_coe hreal) le_rfl
    exact hterm.trans (le_sSup ⟨x, rfl⟩)
  · have hxTop : f x = ⊤ := le_antisymm le_top (not_lt.mp (fun h => hx (mem_effective_domain.mpr h)))
    simp [hxTop]

/-- The Fenchel conjugate of a proper extended-real-valued function under any
real bilinear pairing is everywhere strictly above bottom. -/
theorem fenchelConjugateBilin_ne_bot_of_proper {F : Type*}
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (hf : IsProperExtendedRealFunction f) (y : F) :
    fenchelConjugateBilin p f y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf.effective_domain_nonempty
  have hxreal := EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hx)) (hf.ne_bot x)
  have hle : (p x y : EReal) - f x ≤ fenchelConjugateBilin p f y := by
    rw [fenchelConjugateBilin_apply]
    exact le_sSup ⟨x, rfl⟩
  rw [← hxreal, ← EReal.coe_sub] at hle
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hle)

end
