/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Data.EReal.FiniteSum

/-!
# Finite sums of coordinate perspectives

For a scalar extended-real function `φ`, `coordinatePerspectiveSum`
adds the terms `y i * φ (x i / y i)` when every scale coordinate
`y i` is positive and takes the value `⊤` otherwise. The module
identifies this construction with a sum of scalar perspectives and
proves convexity when `φ` is convex and avoids `⊥`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The finite-coordinate perspective sum `d_φ`, given by the sum `∑ i, y i * φ (x i / y i)` when all
coordinates of `y` are positive and by `+∞` otherwise. Specializing `ι` to `Fin N` recovers the
usual coordinate model of `ℝ^N × ℝ^N`. -/
noncomputable def coordinatePerspectiveSum (ι : Type*) [Fintype ι] (φ : ℝ → EReal) :
    ((ι → ℝ) × (ι → ℝ)) → EReal :=
  fun p ↦
    if ∀ i, 0 < p.2 i then
      ∑ i, (p.2 i : EReal) * φ (p.1 i / p.2 i)
    else
      ⊤

-- Proof sketch: unfold `coordinatePerspectiveSum` and simplify the positive branch of the defining
-- `if` using the hypothesis that every coordinate of `y` is positive.
/-- If every coordinate of `y` is positive, then `coordinatePerspectiveSum ι φ (x, y)` is the
finite sum `∑ i, y i * φ (x i / y i)`. -/
theorem coordinatePerspectiveSum_apply_of_pos (ι : Type*) [Fintype ι] (φ : ℝ → EReal)
    (x y : ι → ℝ)
    (hy : ∀ i, 0 < y i) :
    coordinatePerspectiveSum ι φ (x, y) = ∑ i, (y i : EReal) * φ (x i / y i) := by
  -- Unfold the definition and select the positive branch using the coordinatewise positivity
  -- assumption on `y`.
  simp [coordinatePerspectiveSum, hy]

/-- The scalar perspective evaluated at a swapped pair avoids `⊥` if `φ` never attains `⊥`. -/
private theorem swapped_perspective_ne_bot (φ : ℝ → EReal) (hφ_noBot : ∀ t, φ t ≠ ⊥)
    (p : ℝ × ℝ) :
    perspective φ (p.2, p.1) ≠ ⊥ := by
  by_cases hp : 0 < p.2
  · -- On the positive branch, a nonnegative real factor times a non-`⊥` value is still non-`⊥`.
    rw [perspective_apply_of_pos φ hp, EReal.mul_ne_bot]
    refine ⟨Or.inl (EReal.coe_ne_bot p.2), Or.inr (hφ_noBot _), Or.inl (EReal.coe_ne_top p.2),
      Or.inl (EReal.coe_nonneg.mpr hp.le)⟩
  · have hp_nonpos : p.2 ≤ 0 := le_of_not_gt hp
    -- On the nonpositive branch, the perspective is `⊤`, hence certainly not `⊥`.
    rw [perspective_apply_of_nonpos φ hp_nonpos]
    simp

/-- If `φ` never attains `⊥`, the finite-coordinate perspective sum at `(x, y)` equals
the sum of the scalar perspectives evaluated at the scale and argument pairs `(y i, x i)`. -/
theorem coordinatePerspectiveSum_eq_sum_perspective (ι : Type*) [Fintype ι] (φ : ℝ → EReal)
    (hφ_noBot : ∀ t, φ t ≠ ⊥) (x y : ι → ℝ) :
    coordinatePerspectiveSum ι φ (x, y) = ∑ i, perspective φ (y i, x i) := by
  by_cases hypos : ∀ i, 0 < y i
  · -- On the positive orthant, both definitions reduce to the same explicit weighted sum.
    rw [coordinatePerspectiveSum_apply_of_pos ι φ x y hypos]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [perspective_apply_of_pos φ (hypos i)]
    -- The scalar perspective argument is `x i / y i` after identifying real scalar multiplication
    -- with multiplication.
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  · obtain ⟨i, hyi⟩ := not_forall.mp hypos
    -- A nonpositive coordinate contributes `⊤`, and all summands avoid `⊥`.
    rw [coordinatePerspectiveSum, ite_eq_right hypos]
    symm
    by_contra hsum_ne_top
    have hsum :
        (x, y) ∈ effective_domain
          (fun p : (ι → ℝ) × (ι → ℝ) ↦ ∑ j, perspective φ (p.2 j, p.1 j)) :=
      mem_effective_domain_iff_ne_top.mpr hsum_ne_top
    have hi :=
      (mem_effectiveDomain_finset_sumOn_iff_forall
        (fun j (p : (ι → ℝ) × (ι → ℝ)) ↦ perspective φ (p.2 j, p.1 j)) Finset.univ
        (fun j _ p ↦ swapped_perspective_ne_bot φ hφ_noBot (p.1 j, p.2 j)) (x, y)).mp
        hsum i (Finset.mem_univ i)
    have hterm_top : perspective φ (y i, x i) = ⊤ :=
      perspective_apply_of_nonpos φ (le_of_not_gt hyi)
    exact (mem_effective_domain_iff_ne_top.mp hi) hterm_top

/-- Swapping the scalar coordinates preserves convexity of the real-height perspective epigraph
when the real-height epigraph of `φ` is convex. -/
private theorem convex_epigraph_swapped_perspective (φ : ℝ → EReal)
    (hφ_convex : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (realEpigraph (fun p : ℝ × ℝ ↦ perspective φ (p.2, p.1))) := by
  have hperspective_convex : Convex ℝ (realEpigraph (perspective φ)) :=
    convex_epigraph_perspective φ hφ_convex
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨⟨ξ₁, η₁⟩, t₁⟩
  rcases q with ⟨⟨ξ₂, η₂⟩, t₂⟩
  have hp' : ((η₁, ξ₁), t₁) ∈ realEpigraph (perspective φ) := by
    -- Reorder the scalar coordinates to fit the scalar perspective epigraph.
    simpa [mem_realEpigraph] using hp
  have hq' : ((η₂, ξ₂), t₂) ∈ realEpigraph (perspective φ) := by
    -- The second endpoint is handled by the same swap.
    simpa [mem_realEpigraph] using hq
  have hcombo' :
      a • ((η₁, ξ₁), t₁) + b • ((η₂, ξ₂), t₂) ∈ realEpigraph (perspective φ) := by
    -- Convexity of the unswapped perspective epigraph controls the swapped convex combination.
    exact (convex_iff_forall_pos.mp hperspective_convex) hp' hq' ha hb hab
  -- Reorder the scalar coordinates back to the swapped perspective.
  simpa [mem_realEpigraph, Prod.smul_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc,
    add_comm, add_left_comm, add_assoc] using hcombo'

/-- A point in the effective domain of the finite-coordinate perspective sum lies in the effective
domain of the swapped scalar perspective at every coordinate if `φ` never attains `⊥`. -/
private theorem mem_effectiveDomain_swapped_perspective_of_mem_coordinatePerspectiveSum
    (ι : Type*) [Fintype ι] (φ : ℝ → EReal) (hφ_noBot : ∀ t, φ t ≠ ⊥) {x y : ι → ℝ}
    (hxy : (x, y) ∈ effective_domain (coordinatePerspectiveSum ι φ)) :
    ∀ i, (x i, y i) ∈ effective_domain (fun p : ℝ × ℝ ↦ perspective φ (p.2, p.1)) := by
  have hsum :
      (x, y) ∈ effective_domain
        (fun p : (ι → ℝ) × (ι → ℝ) ↦ ∑ j, perspective φ (p.2 j, p.1 j)) := by
    rw [mem_effective_domain] at hxy ⊢
    simpa only [coordinatePerspectiveSum_eq_sum_perspective ι φ hφ_noBot x y] using hxy
  intro i
  exact (mem_effectiveDomain_finset_sumOn_iff_forall
    (fun j (p : (ι → ℝ) × (ι → ℝ)) ↦ perspective φ (p.2 j, p.1 j)) Finset.univ
    (fun j _ p ↦ swapped_perspective_ne_bot φ hφ_noBot (p.1 j, p.2 j)) (x, y)).mp
    hsum i (Finset.mem_univ i)

/-- If `φ : ℝ → EReal` never attains `⊥` and has convex real-height epigraph, then the
finite-coordinate perspective sum has convex real-height epigraph. The sum takes the values
`∑ i, y i * φ (x i / y i)` on the positive orthant in `y` and `+∞` elsewhere. -/
theorem convex_coordinatePerspectiveSum (ι : Type*) [Fintype ι] (φ : ℝ → EReal)
    (hφ_noBot : ∀ t, φ t ≠ ⊥)
    (hφ_convex : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : (((ι → ℝ) × (ι → ℝ)) × ℝ) |
      coordinatePerspectiveSum ι φ p.1 ≤ (p.2 : EReal)} := by
  -- Rewrite as a finite sum of scalar perspectives and add the coordinatewise Jensen inequalities.
  change Convex ℝ (realEpigraph (coordinatePerspectiveSum ι φ))
  refine (convex_epigraph_iff_jensen_on_dom (coordinatePerspectiveSum ι φ)).2 ?_
  intro p q hp hq α hα hα_lt_one
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  let αE : EReal := α
  let βE : EReal := (1 - α : ℝ)
  have hαE_nonneg : 0 ≤ αE := by
    exact EReal.coe_nonneg.mpr hα.le
  have hβE_nonneg : 0 ≤ βE := by
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (le_of_lt hα_lt_one))
  have hαE_ne_top : αE ≠ ⊤ := EReal.coe_ne_top α
  have hβE_ne_top : βE ≠ ⊤ := EReal.coe_ne_top (1 - α)
  have hscalar_jensen :
      ∀ {u v : ℝ × ℝ},
        u ∈ effective_domain (fun z : ℝ × ℝ ↦ perspective φ (z.2, z.1)) →
        v ∈ effective_domain (fun z : ℝ × ℝ ↦ perspective φ (z.2, z.1)) →
        perspective φ ((α • u + (1 - α) • v).2, (α • u + (1 - α) • v).1) ≤
          αE * perspective φ (u.2, u.1) + βE * perspective φ (v.2, v.1) := by
    intro u v hu hv
    simpa [αE, βE] using
      ((convex_epigraph_iff_jensen_on_dom (fun z : ℝ × ℝ ↦ perspective φ (z.2, z.1))).1
        (convex_epigraph_swapped_perspective φ hφ_convex) hu hv hα hα_lt_one)
  have hpcoord :
      ∀ i, (x₁ i, y₁ i) ∈ effective_domain (fun z : ℝ × ℝ ↦ perspective φ (z.2, z.1)) :=
    mem_effectiveDomain_swapped_perspective_of_mem_coordinatePerspectiveSum ι φ hφ_noBot hp
  have hqcoord :
      ∀ i, (x₂ i, y₂ i) ∈ effective_domain (fun z : ℝ × ℝ ↦ perspective φ (z.2, z.1)) :=
    mem_effectiveDomain_swapped_perspective_of_mem_coordinatePerspectiveSum ι φ hφ_noBot hq
  have hpointwise :
      ∀ i,
        perspective φ
            (((α • y₁ + (1 - α) • y₂) i), ((α • x₁ + (1 - α) • x₂) i)) ≤
          αE * perspective φ (y₁ i, x₁ i) + βE * perspective φ (y₂ i, x₂ i) := by
    intro i
    -- Apply the scalar Jensen inequality at the `i`th coordinate pair.
    simpa [αE, βE, Pi.smul_apply, Pi.add_apply, Prod.smul_mk, smul_eq_mul, mul_comm,
      mul_left_comm, mul_assoc] using hscalar_jensen (hpcoord i) (hqcoord i)
  calc
    coordinatePerspectiveSum ι φ (α • (x₁, y₁) + (1 - α) • (x₂, y₂))
        = ∑ i,
            perspective φ
              (((α • y₁ + (1 - α) • y₂) i), ((α • x₁ + (1 - α) • x₂) i)) := by
            -- Rewrite the coordinate divergence of the convex combination as a finite sum of
            -- scalar perspectives.
            simpa [Prod.smul_mk] using
              coordinatePerspectiveSum_eq_sum_perspective ι φ hφ_noBot
                (α • x₁ + (1 - α) • x₂) (α • y₁ + (1 - α) • y₂)
    _ ≤ ∑ i, (αE * perspective φ (y₁ i, x₁ i) + βE * perspective φ (y₂ i, x₂ i)) := by
          -- Sum the coordinatewise Jensen inequalities over the finite index set.
          exact Finset.sum_le_sum fun i _ ↦ hpointwise i
    _ = ∑ i, αE * perspective φ (y₁ i, x₁ i) +
          ∑ i, βE * perspective φ (y₂ i, x₂ i) := by
            rw [Finset.sum_add_distrib]
    _ = αE * ∑ i, perspective φ (y₁ i, x₁ i) +
          βE * ∑ i, perspective φ (y₂ i, x₂ i) := by
            -- Pull the two nonnegative coefficients through the finite sums.
            have hxsum :
                ∑ i, αE * perspective φ (y₁ i, x₁ i) =
                  αE * ∑ i, perspective φ (y₁ i, x₁ i) := by
              symm
              exact EReal.mul_finset_sum_of_nonneg_of_ne_top αE hαE_nonneg hαE_ne_top Finset.univ
                (fun i ↦ perspective φ (y₁ i, x₁ i))
            have hysum :
                ∑ i, βE * perspective φ (y₂ i, x₂ i) =
                  βE * ∑ i, perspective φ (y₂ i, x₂ i) := by
              symm
              exact EReal.mul_finset_sum_of_nonneg_of_ne_top βE hβE_nonneg hβE_ne_top Finset.univ
                (fun i ↦ perspective φ (y₂ i, x₂ i))
            rw [hxsum, hysum]
    _ = (α : EReal) * coordinatePerspectiveSum ι φ (x₁, y₁) +
          (((1 - α : ℝ) : EReal) * coordinatePerspectiveSum ι φ (x₂, y₂)) := by
            -- Rewrite the two endpoint scalar sums back into the original coordinate divergence.
            rw [← coordinatePerspectiveSum_eq_sum_perspective ι φ hφ_noBot x₁ y₁,
              ← coordinatePerspectiveSum_eq_sum_perspective ι φ hφ_noBot x₂ y₂]

end ERealFunction
