/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Simplex
public import ReasLib.Analysis.Convex.FunctionOn
import ReasLib.Analysis.Convex.FiniteCombination

/-!
# Upper bounds on a simplex

An extended-real convex function on a real coordinate space has a uniform real upper
bound on any simplex contained in its effective domain. A common upper bound for
the vertex values bounds the whole simplex by the convex combination inequality.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

public section

open scoped BigOperators

/-- An extended-real function convex on the whole coordinate space is bounded above
by a real constant on any simplex contained in its effective domain. -/
lemma ConvexFunctionOn.exists_real_upper_bound_on_simplex {n m : ℕ} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {P : Set (Fin n → Real)}
    (hP : IsSimplex n m P) (hPdom : P ⊆ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    ∃ M : Real, ∀ z ∈ P, f z ≤ (M : EReal) := by
  classical
  rcases hP with ⟨b, hb, rfl⟩
  -- Choose a real bound from the finitely many vertex values.
  let s : Finset Real :=
    (Finset.univ : Finset (Fin (m + 1))).image fun i => (f (b i)).toReal
  have hs : s.Nonempty := by
    refine (Finset.image_nonempty).2 ?_
    exact (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
  let M : Real := s.max' hs
  refine ⟨M, ?_⟩
  intro z hz
  have hvertex_le : ∀ i : Fin (m + 1), f (b i) ≤ (M : EReal) := by
    intro i
    have hbi : b i ∈ convexHull Real (Set.range b) :=
      (subset_convexHull (𝕜 := Real) (s := Set.range b)) ⟨i, rfl⟩
    have hbi_dom : b i ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f :=
      hPdom hbi
    have hltTop : f (b i) < (⊤ : EReal) := by
      have : b i ∈ (Set.univ : Set (Fin n → Real)) ∧ f (b i) < (⊤ : EReal) := by
        simpa [effectiveDomain_eq] using hbi_dom
      exact this.2
    have hneTop : f (b i) ≠ (⊤ : EReal) := (lt_top_iff_ne_top).1 hltTop
    have hle_toReal : f (b i) ≤ ((f (b i)).toReal : EReal) :=
      EReal.le_coe_toReal (x := f (b i)) hneTop
    have htoReal_mem : (f (b i)).toReal ∈ s := by
      refine Finset.mem_image.2 ?_
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have htoReal_le : (f (b i)).toReal ≤ M := s.le_max' _ htoReal_mem
    have hcoe_le : ((f (b i)).toReal : EReal) ≤ (M : EReal) := by
      exact_mod_cast htoReal_le
    exact le_trans hle_toReal hcoe_le
  -- Represent `z` as a convex combination of vertices.
  obtain ⟨w, hw0, hw1, rfl⟩ :=
    mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hz
  have hμ' :
      ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        f (b i) ≤ (M : EReal) := by
    intro i hi
    simpa using hvertex_le i
  have hw0' : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ w i := by
    intro i hi
    exact hw0 i
  have hw1' : (Finset.univ : Finset (Fin (m + 1))).sum w = 1 := by
    simpa using hw1
  have hle :=
    ConvexFunctionOn.le_affineCombination_real (hf := hf)
      (s := (Finset.univ : Finset (Fin (m + 1)))) (x := b) (μ := fun _ => M) (w := w)
      hμ' hw0' hw1'
  -- Simplify the right-hand side to `M`.
  have hsum :
      (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i * M : Real) = M := by
    have hw1'' :
        (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i) = 1 := by
      simpa using hw1
    calc
      (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i * M : Real)
          = (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i) * M := by
              simpa using
                (Finset.sum_mul (s := (Finset.univ : Finset (Fin (m + 1)))) (f := w) (a := M)).symm
      _ = (1 : Real) * M := by simp [hw1'']
      _ = M := by simp
  have hle' :
      f (∑ i : Fin (m + 1), w i • b i) ≤ ((∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i * M : Real) : EReal) := by
    -- Convert the affine combination back to a linear combination (sum weights = 1).
    have hw1'' :
        (∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i) = 1 := by
      simpa using hw1
    simpa [Finset.affineCombination_eq_linear_combination, hw1''] using hle
  simpa [hsum] using hle'
