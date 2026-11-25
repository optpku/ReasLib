module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Data.Matrix.Mul

public section

open scoped BigOperators

namespace ReasLib.Analysis.Convex

/-- The maximum of a nonempty finite family of real scores equals the supremum of its
standard simplex weighted averages. -/
lemma sup'_eq_sSup_stdSimplex_weighted_sum
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f =
      sSup (Set.range fun u : Convexity.StdSimplex ℝ ι ↦ ∑ i, u.weights i * f i) := by
  classical
  let S : Set ℝ := Set.range fun u : Convexity.StdSimplex ℝ ι ↦ ∑ i, u.weights i * f i
  have hS_nonempty : S.Nonempty := by
    let i0 : ι := Classical.choice ‹Nonempty ι›
    refine ⟨f i0, ?_⟩
    refine ⟨Convexity.StdSimplex.single (R := ℝ) i0, ?_⟩
    simpa [dotProduct, Finsupp.single_eq_pi_single] using
      (single_dotProduct (v := f) (x := (1 : ℝ)) (i := i0))
  have hS_bdd : BddAbove S := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_⟩
    rintro y ⟨u, rfl⟩
    have hpointwise :
        ∀ i : ι, u.weights i * f i ≤
          u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
      intro i
      exact
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' f (Finset.mem_univ i))
          (u.nonneg i)
    calc
      ∑ i, u.weights i * f i ≤
          ∑ i, u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
            exact Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = (∑ i, u.weights i) * Finset.univ.sup' Finset.univ_nonempty f := by
            rw [Finset.sum_mul]
      _ = Finset.univ.sup' Finset.univ_nonempty f := by
            have htotal : ∑ i, u.weights i = 1 := by
              simpa [Finsupp.sum_fintype] using u.total
            simp [htotal]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i hi
    refine le_csSup hS_bdd ?_
    refine ⟨Convexity.StdSimplex.single (R := ℝ) i, ?_⟩
    simpa [dotProduct, Finsupp.single_eq_pi_single] using
      (single_dotProduct (v := f) (x := (1 : ℝ)) (i := i))
  · refine csSup_le hS_nonempty ?_
    rintro y ⟨u, rfl⟩
    have hpointwise :
        ∀ i : ι, u.weights i * f i ≤
          u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
      intro i
      exact
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' f (Finset.mem_univ i))
          (u.nonneg i)
    calc
      ∑ i, u.weights i * f i ≤
          ∑ i, u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
            exact Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = (∑ i, u.weights i) * Finset.univ.sup' Finset.univ_nonempty f := by
            rw [Finset.sum_mul]
      _ = Finset.univ.sup' Finset.univ_nonempty f := by
            have htotal : ∑ i, u.weights i = 1 := by
              simpa [Finsupp.sum_fintype] using u.total
            simp [htotal]

end ReasLib.Analysis.Convex
