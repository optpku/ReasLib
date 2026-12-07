/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.Polynomial.ScaleVariable
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm

/-!
# Root bounds under rotation

Substitution of a unit-modulus multiple of the variable preserves a common norm bound
on the roots of a nonzero complex polynomial.
-/

public section

namespace Polynomial

/-- If all roots of a nonzero complex polynomial have norm at most `r`, the same bound
holds after scaling the variable by `ω` of norm one. -/
lemma roots_scaleVariable_norm_le {r : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) {p : ℂ[X]} (hp : p ≠ 0)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ r) : ∀ w ∈ (scaleVariable ω p).roots, ‖w‖ ≤ r := by
  intro w hw
  have hev : p.eval (ω * w) = 0 := by
    have := (mem_roots'.1 hw).2
    rwa [IsRoot, eval_scaleVariable] at this
  have hmem : ω * w ∈ p.roots := mem_roots'.2 ⟨hp, hev⟩
  have := hroots _ hmem
  rwa [Complex.norm_mul, hω, one_mul] at this

end Polynomial
