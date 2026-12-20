/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Tactic.Linarith

/-!
# Firm nonexpansiveness of proximal points

For a proper lower semicontinuous convex function on a real inner-product
space, singleton proximal points `u` and `v` at inputs `x` and `y` satisfy
`⟪x - y, u - v⟫ ≥ ‖u - v‖²`. The inequality follows from monotonicity of
the convex subdifferential and implies `‖u - v‖ ≤ ‖x - y‖`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]
open InnerProductSpace (toDualMap)

/-- Singleton proximal points of a proper lower semicontinuous convex function satisfy
the firm nonexpansive inner-product inequality. -/
theorem prox_eq_singleton_firmly_nonexpansive
    (f : E → EReal)
    (x y u v : E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hx : prox[f] x = {u}) (hy : prox[f] y = {v}) :
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ) := by
  -- The source theorem needs the original proper/closed/convex hypotheses; singleton proximal
  -- data alone is not enough outside the convex setting.
  let _ := hf_closed
  -- Convert the singleton proximal identities into the canonical strong-dual subgradients.
  have hx_sub :
      toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u := by
    rcases proximal_singleton_support f hf_proper hf_convex x u hx with
      ⟨hu_eff, hsupport⟩
    rw [mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hu_eff, ?_⟩
    intro z hz
    have hsupport_add :
        ((inner ℝ (x - u) (z - u) : ℝ) : EReal) + f u ≤ f z :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).1 (hsupport z hz)
    change f z ≥ f u + (((inner ℝ (x - u) (z - u) : ℝ) : EReal))
    simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using hsupport_add
  have hy_sub :
      toDualMap ℝ E (y - v) ∈ strongDualSubdifferential f v := by
    rcases proximal_singleton_support f hf_proper hf_convex y v hy with
      ⟨hv_eff, hsupport⟩
    rw [mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hv_eff, ?_⟩
    intro z hz
    have hsupport_add :
        ((inner ℝ (y - v) (z - v) : ℝ) : EReal) + f v ≤ f z :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot v))
        (.inl (mem_effective_domain.mp hv_eff).ne)).1 (hsupport z hz)
    change f z ≥ f v + (((inner ℝ (y - v) (z - v) : ℝ) : EReal))
    simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using hsupport_add
  -- Feed the two residual subgradients into the owner-level firm nonexpansive inequality.
  exact
    toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive
      (f := f) x y u v hx_sub hy_sub (hf_proper.ne_bot u) (hf_proper.ne_bot v)

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]
open InnerProductSpace (toDualMap)

/-- The distance between singleton proximal points of a proper lower semicontinuous convex
function is at most the distance between their base points. -/
theorem prox_eq_singleton_nonexpansive
    (f : E → EReal)
    (x y u v : E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hx : prox[f] x = {u}) (hy : prox[f] y = {v}) :
    ‖u - v‖ ≤ ‖x - y‖ := by
  -- Apply `prox_eq_singleton_firmly_nonexpansive` under the same textbook hypotheses and then use
  -- `real_inner_le_norm`.
  have hfirm :=
    prox_eq_singleton_firmly_nonexpansive
      (f := f) x y u v hf_proper hf_closed hf_convex hx hy
  -- Bound the firm inner product by Cauchy--Schwarz to reach a scalar inequality.
  have hcs : inner ℝ (x - y) (u - v) ≤ ‖x - y‖ * ‖u - v‖ := by
    exact real_inner_le_norm (x - y) (u - v)
  have hbound : ‖u - v‖ ^ (2 : ℕ) ≤ ‖x - y‖ * ‖u - v‖ := by
    linarith
  -- Normalize the square and conclude using nonnegativity of norms.
  rw [pow_two] at hbound
  nlinarith [hbound, norm_nonneg (u - v), norm_nonneg (x - y)]

end
