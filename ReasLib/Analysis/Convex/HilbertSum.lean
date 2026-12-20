/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Data.EReal.FiniteSum

/-!
# Convex functions on Hilbert direct sums

An extended-real function on a Hilbert direct sum is formed from
coordinate functions by summing their values for a finite index
type and taking the supremum of finite partial sums for an
infinite index type. The resulting function has a convex real
epigraph if the coordinate functions have convex real epigraphs
and avoid negative infinity. For an infinite index type the
convexity result assumes nonnegative coordinate functions.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 8.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open Set
open scoped BigOperators

universe u v

namespace ERealFunction

variable {I : Type v} {H : I → Type u}

/-- The lower bound on `sInf (Set.range (f i))` implies every
coordinate value is nonnegative. -/
private theorem coordinate_nonneg_of_sInf_nonneg
    (f : ∀ i, H i → EReal) (hsInf : ∀ i, 0 ≤ sInf (Set.range (f i))) :
    ∀ i z, 0 ≤ f i z := by
  -- Each value lies above the infimum of the coordinate function range.
  intro i z
  exact le_trans (hsInf i) (sInf_le (Set.mem_range_self z))

variable [∀ i, NormedAddCommGroup (H i)]

/-- The function obtained from a family of coordinate functions on a Hilbert sum by taking the
ordinary total sum when the index type is finite, and otherwise the supremum of all finite partial
sums. -/
noncomputable def hilbertSumFunction (f : ∀ i, H i → EReal) : lp H 2 → EReal := by
  classical
  exact fun x ↦
    if _hI : Finite I then
      let _ : Fintype I := @Fintype.ofFinite I _hI
      ∑ i, f i (x i)
    else
      sSup (Set.range fun J : Finset I ↦ J.sum (fun i ↦ f i (x i)))

/- The textbook direct-sum surface `⨁ i, f i` for coordinate functions on a Hilbert sum. -/
scoped[ERealFunction] notation3 "⨁ "(...)", " r:(scoped f => hilbertSumFunction f) => r

-- Proof sketch: unfold `hilbertSumFunction` and simplify the finite branch of the defining `if`.
/-- For a finite index type, `hilbertSumFunction` is the ordinary sum of the coordinate
functions. -/
theorem hilbertSumFunction_apply_of_finite [∀ i, InnerProductSpace ℝ (H i)]
    (f : ∀ i, H i → EReal) [Finite I] (x : lp H 2) :
    (⨁ i, f i) x =
      (let _ : Fintype I := Fintype.ofFinite I
       ∑ i, f i (x i)) := by
  -- In the finite branch, the defining `if` picks the ordinary total sum.
  have hI : Finite I := inferInstance
  simp [hilbertSumFunction, hI]

-- Proof sketch: unfold `hilbertSumFunction` and simplify the infinite branch of the defining
-- `if`.
/-- For an infinite index type, `hilbertSumFunction` is the supremum of its finite partial sums. -/
theorem hilbertSumFunction_apply_of_infinite [∀ i, InnerProductSpace ℝ (H i)]
    (f : ∀ i, H i → EReal) [Infinite I] (x : lp H 2) :
    (⨁ i, f i) x = sSup (Set.range fun J : Finset I ↦ J.sum (fun i ↦ f i (x i))) := by
  -- In the infinite branch, the defining `if` reduces to the supremum of finite partial sums.
  have hI : ¬ Finite I := not_finite_iff_infinite.mpr inferInstance
  simp [hilbertSumFunction, hI]

variable [∀ i, InnerProductSpace ℝ (H i)]

/-- In the finite branch, domain membership for the Hilbert-sum
function forces domain membership in every coordinate. -/
private theorem coordinate_dom_of_mem_dom_hilbertSumFunction_finite
    (f : ∀ i, H i → EReal) (hnoBot : ∀ i x, f i x ≠ ⊥) [Finite I]
    {x : lp H 2} (hx : x ∈ effective_domain (hilbertSumFunction f)) :
    ∀ i, x i ∈ effective_domain (f i) := by
  let _ : Fintype I := Fintype.ofFinite I
  have hsum : x ∈ effective_domain (fun y : lp H 2 ↦ ∑ i, f i (y i)) := by
    rw [mem_effective_domain, hilbertSumFunction_apply_of_finite] at hx
    exact mem_effective_domain.mpr hx
  exact fun i ↦
    (mem_effectiveDomain_finset_sumOn_iff_forall (fun i (y : lp H 2) ↦ f i (y i))
      Finset.univ (fun i _ y ↦ hnoBot i (y i)) x).mp hsum i (Finset.mem_univ i)

/-- In the infinite branch, any coordinate value is bounded above by
the supremum of finite partial sums, so domain membership descends to each coordinate. -/
private theorem coordinate_dom_of_mem_dom_hilbertSumFunction_infinite
    (f : ∀ i, H i → EReal) [Infinite I] {x : lp H 2}
    (hx : x ∈ effective_domain (hilbertSumFunction f)) :
    ∀ i, x i ∈ effective_domain (f i) := by
  -- A singleton partial sum sits below the supremum, so no coordinate can equal `⊤`.
  intro i
  rw [mem_effective_domain]
  rw [mem_effective_domain, hilbertSumFunction_apply_of_infinite] at hx
  have hsingle :
      f i (x i) ≤ sSup (Set.range fun J : Finset I ↦ J.sum (fun j ↦ f j (x j))) := by
    -- The singleton partial sum is one of the terms under the supremum.
    simpa using
      (le_sSup (Set.mem_range_self ({i} : Finset I)) :
        ({i} : Finset I).sum (fun j ↦ f j (x j)) ≤
          sSup (Set.range fun J : Finset I ↦ J.sum (fun j ↦ f j (x j))))
  exact lt_of_le_of_lt hsingle hx

/-- Every finite partial sum of the Hilbert-sum function satisfies the
coordinatewise Jensen inequality. -/
private theorem finite_partial_sum_jensen
    (f : ∀ i, H i → EReal) (hconv : ∀ i, Convex ℝ (realEpigraph (f i)))
    {x y : lp H 2} {α : ℝ} (hα : 0 < α) (hα_lt_one : α < 1) (J : Finset I)
    (hxdom : ∀ i ∈ J, x i ∈ effective_domain (f i)) (hydom : ∀ i ∈ J, y i ∈ effective_domain (f i)) :
    J.sum (fun i ↦ f i ((α • x + (1 - α) • y) i)) ≤
      (α : EReal) * J.sum (fun i ↦ f i (x i)) +
        (((1 - α : ℝ) : EReal) * J.sum (fun i ↦ f i (y i))) := by
  let αE : EReal := α
  let βE : EReal := (1 - α : ℝ)
  have hαE_nonneg : 0 ≤ αE := by
    exact EReal.coe_nonneg.mpr hα.le
  have hβE_nonneg : 0 ≤ βE := by
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (le_of_lt hα_lt_one))
  have hαE_ne_top : αE ≠ ⊤ := EReal.coe_ne_top α
  have hβE_ne_top : βE ≠ ⊤ := EReal.coe_ne_top (1 - α)
  have hpointwise :
      ∀ i ∈ J,
        f i ((α • x + (1 - α) • y) i) ≤ αE * f i (x i) + βE * f i (y i) := by
    intro i hi
    -- Apply the Jensen characterization to the `i`th coordinate function.
    have hJ := (convex_realEpigraph_iff_jensen_on_effective_domain (f i)).1 (hconv i)
    simpa [αE, βE, lp.coeFn_add, lp.coeFn_smul, Pi.smul_apply, Pi.add_apply] using
      hJ (hxdom i hi) (hydom i hi) hα hα_lt_one
  calc
    J.sum (fun i ↦ f i ((α • x + (1 - α) • y) i))
        ≤ J.sum (fun i ↦ αE * f i (x i) + βE * f i (y i)) := by
          -- Sum the pointwise coordinate inequalities over the finite set `J`.
          exact Finset.sum_le_sum fun i hi ↦ hpointwise i hi
    _ = J.sum (fun i ↦ αE * f i (x i)) + J.sum (fun i ↦ βE * f i (y i)) := by
          rw [Finset.sum_add_distrib]
    _ = αE * J.sum (fun i ↦ f i (x i)) + βE * J.sum (fun i ↦ f i (y i)) := by
          -- Pull the two nonnegative finite scalars outside the finite sums.
          have hxsum :
              J.sum (fun i ↦ αE * f i (x i)) = αE * J.sum (fun i ↦ f i (x i)) := by
            symm
            exact
              EReal.mul_finset_sum_of_nonneg_of_ne_top αE hαE_nonneg hαE_ne_top J
                (fun i ↦ f i (x i))
          have hysum :
              J.sum (fun i ↦ βE * f i (y i)) = βE * J.sum (fun i ↦ f i (y i)) := by
            symm
            exact
              EReal.mul_finset_sum_of_nonneg_of_ne_top βE hβE_nonneg hβE_ne_top J
                (fun i ↦ f i (y i))
          rw [hxsum, hysum]
    _ = (α : EReal) * J.sum (fun i ↦ f i (x i)) +
          (((1 - α : ℝ) : EReal) * J.sum (fun i ↦ f i (y i))) := by
          simp [αE, βE]

-- Proof sketch: in the finite case, sum the coordinatewise convexity inequalities over all
-- indices. In the infinite case, the range bounds give nonnegative finite partial sums.
-- Apply Jensen to each finite partial sum, bound the two endpoint sums by their suprema,
-- and then take the supremum over all finite subsets.
/-- If the coordinate functions never take the value −∞ and have convex real epigraphs, then
their Hilbert-sum function has a convex real epigraph whenever the index type is finite or each
coordinate function is bounded below by zero. -/
theorem convex_realEpigraph_hilbertSumFunction
    (f : ∀ i, H i → EReal)
    (hnoBot : ∀ i x, f i x ≠ ⊥)
    (hconv : ∀ i, Convex ℝ (realEpigraph (f i)))
    (hfinite_or_nonneg : Finite I ∨ ∀ i, 0 ≤ sInf (Set.range (f i))) :
    Convex ℝ (realEpigraph (hilbertSumFunction f)) := by
  -- Apply the strict Jensen characterization to the Hilbert sum.
  refine (convex_realEpigraph_iff_jensen_on_effective_domain (hilbertSumFunction f)).2 ?_
  intro x y hx hy α hα hα_lt_one
  by_cases hI : Finite I
  · let _ : Fintype I := @Fintype.ofFinite I hI
    have hxcoord := @coordinate_dom_of_mem_dom_hilbertSumFunction_finite I H _ _ f hnoBot hI x hx
    have hycoord := @coordinate_dom_of_mem_dom_hilbertSumFunction_finite I H _ _ f hnoBot hI y hy
    -- In the finite case, the Hilbert-sum function is the ordinary total sum.
    simp only [@hilbertSumFunction_apply_of_finite I H _ _ f hI]
    simpa using
      (finite_partial_sum_jensen f hconv (x := x) (y := y)
        (hα := hα) (hα_lt_one := hα_lt_one) (J := Finset.univ)
        (fun i _ ↦ hxcoord i) (fun i _ ↦ hycoord i))
  · have hnonneg : ∀ i, 0 ≤ sInf (Set.range (f i)) := by
      rcases hfinite_or_nonneg with hfinite | hnonneg
      · exact (hI hfinite).elim
      · exact hnonneg
    have hInfinite : Infinite I := not_finite_iff_infinite.mp hI
    have hxcoord := @coordinate_dom_of_mem_dom_hilbertSumFunction_infinite I H _ _ f hInfinite x hx
    have hycoord := @coordinate_dom_of_mem_dom_hilbertSumFunction_infinite I H _ _ f hInfinite y hy
    have hcoord_nonneg := coordinate_nonneg_of_sInf_nonneg f hnonneg
    -- In the infinite case, compare each finite partial sum with the corresponding supremum.
    simp only [@hilbertSumFunction_apply_of_infinite I H _ _ f hInfinite]
    refine sSup_le ?_
    intro z hz
    rcases hz with ⟨J, rfl⟩
    have hpartial :
        J.sum (fun i ↦ f i ((α • x + (1 - α) • y) i)) ≤
          (α : EReal) * J.sum (fun i ↦ f i (x i)) +
            (((1 - α : ℝ) : EReal) * J.sum (fun i ↦ f i (y i))) :=
      finite_partial_sum_jensen f hconv (x := x) (y := y)
        (hα := hα) (hα_lt_one := hα_lt_one) (J := J)
        (fun i hi ↦ hxcoord i) (fun i hi ↦ hycoord i)
    have hxpartial_le :
        J.sum (fun i ↦ f i (x i)) ≤
          sSup (Set.range fun K : Finset I ↦ K.sum (fun i ↦ f i (x i))) := by
      -- Every finite partial sum is bounded above by the supremum over all finite subsets.
      exact le_sSup (Set.mem_range_self J)
    have hypartial_le :
        J.sum (fun i ↦ f i (y i)) ≤
          sSup (Set.range fun K : Finset I ↦ K.sum (fun i ↦ f i (y i))) := by
      -- The same supremum bound holds at the second endpoint.
      exact le_sSup (Set.mem_range_self J)
    have hα_mul :
        (α : EReal) * J.sum (fun i ↦ f i (x i)) ≤
          (α : EReal) * sSup (Set.range fun K : Finset I ↦ K.sum (fun i ↦ f i (x i))) := by
      -- Multiply the partial-sum bound by the nonnegative coefficient `α`.
      exact mul_le_mul_of_nonneg' le_rfl hxpartial_le
        (Finset.sum_nonneg fun i _ ↦ hcoord_nonneg i (x i)) (EReal.coe_nonneg.mpr hα.le)
    have hβ_mul :
        (((1 - α : ℝ) : EReal) * J.sum (fun i ↦ f i (y i))) ≤
          (((1 - α : ℝ) : EReal) *
            sSup (Set.range fun K : Finset I ↦ K.sum (fun i ↦ f i (y i)))) := by
      -- The second coefficient `1 - α` is also nonnegative.
      exact mul_le_mul_of_nonneg' le_rfl hypartial_le
        (Finset.sum_nonneg fun i _ ↦ hcoord_nonneg i (y i)) (EReal.coe_nonneg.mpr (sub_nonneg.mpr (le_of_lt hα_lt_one)))
    have hrhs_le :
        (α : EReal) * J.sum (fun i ↦ f i (x i)) +
          (((1 - α : ℝ) : EReal) * J.sum (fun i ↦ f i (y i))) ≤
            (α : EReal) * sSup (Set.range fun K : Finset I ↦ K.sum (fun i ↦ f i (x i))) +
              (((1 - α : ℝ) : EReal) *
                sSup (Set.range fun K : Finset I ↦ K.sum (fun i ↦ f i (y i)))) :=
      add_le_add hα_mul hβ_mul
    exact le_trans hpartial hrhs_le

end ERealFunction
