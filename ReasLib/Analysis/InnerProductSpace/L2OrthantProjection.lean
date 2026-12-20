/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Lp.Orthant
public import ReasLib.Analysis.InnerProductSpace.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.l2Space
import ReasLib.Analysis.Convex.OrthantDuality
import ReasLib.Analysis.Convex.ConeProjection

/-!
# Projection onto the nonnegative orthant of ℓ²

In the real space of square-summable families, the nearest point with nonnegative
coordinates is obtained by taking the positive part coordinatewise. The residual
belongs to the polar cone and is orthogonal to the positive part, which gives the
metric projection formula.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 6.
-/

public section

open scoped InnerProductSpace

universe u

namespace lp

variable {I : Type u}

/-- The positive orthant is closed under addition. -/
private theorem nonnegativeOrthant_add_mem {x y : lp (fun _ : I ↦ ℝ) 2}
    (hx : x ∈ nonnegativeOrthant I) (hy : y ∈ nonnegativeOrthant I) :
    x + y ∈ nonnegativeOrthant I := by
  -- Add the coordinatewise inequalities.
  intro i
  exact add_nonneg (hx i) (hy i)

/-- Positive scalar multiples stay in the positive orthant. -/
private theorem nonnegativeOrthant_pos_smul_mem {a : ℝ} (ha : 0 < a) {x : lp (fun _ : I ↦ ℝ) 2}
    (hx : x ∈ nonnegativeOrthant I) :
    a • x ∈ nonnegativeOrthant I := by
  -- Multiply each coordinate inequality by the positive scalar.
  intro i
  exact mul_nonneg (le_of_lt ha) (hx i)

/-- The positive part of an `ℓ²` vector lies in the positive orthant. -/
private theorem posPart_mem_nonnegativeOrthant (x : lp (fun _ : I ↦ ℝ) 2) :
    posPart x ∈ nonnegativeOrthant I := by
  -- Every coordinate is a maximum with `0`, hence nonnegative.
  intro i
  rw [posPart_apply]
  exact le_max_right (x i) (0 : ℝ)

/-- The negated residual of the positive-part decomposition lies in the
positive orthant. -/
private theorem neg_sub_posPart_mem_nonnegativeOrthant (x : lp (fun _ : I ↦ ℝ) 2) :
    -(x - posPart x) ∈ nonnegativeOrthant I := by
  -- Coordinatewise, the negated residual is either `-x i` or `0`.
  intro i
  change 0 ≤ -(x i - posPart x i)
  rw [posPart_apply]
  exact neg_nonneg.mpr (sub_nonpos.mpr (le_max_left _ _))

/-- The positive part is orthogonal to the residual of the
positive-part decomposition. -/
private theorem inner_sub_posPart_posPart_eq_zero (x : lp (fun _ : I ↦ ℝ) 2) :
    ⟪x - posPart x, posPart x⟫_ℝ = 0 := by
  -- Expand the inner product into coordinates and show each term vanishes separately.
  rw [lp.inner_eq_tsum]
  have hterms : ∀ i, ⟪(x - posPart x) i, posPart x i⟫_ℝ = 0 := by
    intro i
    have hcoord : (x - posPart x) i = x i - posPart x i := by
      rfl
    rw [hcoord]
    by_cases hxi : x i ≤ 0
    · rw [posPart_apply, max_eq_right hxi]
      simp
    · have hxi_nonneg : 0 ≤ x i := le_of_lt (lt_of_not_ge hxi)
      rw [posPart_apply, max_eq_left hxi_nonneg]
      simp
  have hfun :
      (fun i ↦ ⟪(x - posPart x) i, posPart x i⟫_ℝ) = 0 := by
    funext i
    exact hterms i
  rw [hfun]
  exact tsum_zero

/-- The metric projection onto the coordinatewise nonnegative cone in `ℓ²(I, ℝ)` is
the coordinatewise positive part. -/
theorem projectionPoint_nonnegativeOrthant_eq_posPart (x : lp (fun _ : I ↦ ℝ) 2) :
    projectionPoint (nonnegativeOrthant I)
      (isChebyshev_of_nonempty_isClosed_convex
        nonnegativeOrthant_nonempty
        isClosed_nonnegativeOrthant
        convex_nonnegativeOrthant) x =
      posPart x := by
  let C : ConvexCone ℝ (lp (fun _ : I ↦ ℝ) 2) :=
    { carrier := nonnegativeOrthant I
      smul_mem' := fun {_} ha {_} hx ↦ nonnegativeOrthant_pos_smul_mem (I := I) ha hx
      add_mem' := fun {_} hx {_} hy ↦ nonnegativeOrthant_add_mem (I := I) hx hy }
  let K : ProperCone ℝ (lp (fun _ : I ↦ ℝ) 2) :=
    ⟨C.toPointedCone <|
        ConvexCone.Pointed.of_nonempty_of_isClosed
          nonnegativeOrthant_nonempty
          isClosed_nonnegativeOrthant,
      isClosed_nonnegativeOrthant⟩
  -- The positive-part decomposition satisfies the proper-cone projection criterion.
  have hp_mem : posPart x ∈ (K : Set (lp (fun _ : I ↦ ℝ) 2)) := by
    exact posPart_mem_nonnegativeOrthant x
  have horth : ⟪x - posPart x, posPart x⟫_ℝ = 0 :=
    inner_sub_posPart_posPart_eq_zero (I := I) x
  let S : Set (lp (fun _ : I ↦ ℝ) 2) := nonnegativeOrthant I
  have hpolarSetS : x - posPart x ∈ Set.polarCone S := by
    have hself : S = Set.dualCone S := by
      simpa [S, nonnegativeOrthant] using
        (Set.isSelfDual_iff.mp (lp.nonnegativeOrthant_isSelfDual (I := I)))
    have hdual :
        -(x - posPart x) ∈ Set.dualCone S := by
      rw [← hself]
      exact neg_sub_posPart_mem_nonnegativeOrthant x
    rw [Set.mem_dualCone_iff] at hdual
    simpa only [neg_neg] using hdual
  have hpolar : x - posPart x ∈ Set.polarCone (K : Set (lp (fun _ : I ↦ ℝ) 2)) :=
    hpolarSetS
  have hproj :
      posPart x =
        projectionPoint (K : Set (lp (fun _ : I ↦ ℝ) 2)) (ProperCone.isChebyshev K) x :=
    ProperCone.eq_projectionPoint_of_mem_of_inner_eq_zero_of_sub_mem_polarCone
      K hp_mem horth hpolar
  -- The proper-cone carrier is definitionally the target orthant, so the projection formulas agree.
  exact hproj.symm

end lp
