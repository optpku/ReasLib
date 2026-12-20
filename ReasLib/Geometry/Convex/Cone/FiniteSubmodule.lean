/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.PositiveSpan
import Mathlib.Tactic

/-!
# Finite conic generators for real coordinate subspaces

The coordinate cone `cone n S` is monotone in its generating set `S`.
Every real subspace of `Fin n → ℝ` admits a finite set of vectors in the
subspace whose coordinate cone contains the subspace. The proof takes a
basis and its negatives, so coefficients of either sign can be represented
using nonnegative multiples of these generators.
-/

@[expose] public section

open scoped BigOperators Pointwise Topology

/-- Monotonicity of the generated cone. -/
lemma coordinateCone_mono
    {n : ℕ} {S T : Set (Fin n → ℝ)} (hST : S ⊆ T) :
    cone n S ⊆ cone n T := by
  simp only [cone_eq_pointedConeHull]
  exact Submodule.span_mono hST

/-- A finite basis yields a finite cone covering a submodule. -/
lemma exists_finite_submodule_cone_generators
    {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    ∃ (SL : Set (Fin n → ℝ)),
      Set.Finite SL ∧ SL ⊆ (L : Set _) ∧ (L : Set _) ⊆ cone n SL := by
  classical
  let b := Module.finBasis ℝ L
  let SL : Set (Fin n → ℝ) :=
    Set.range (fun i : Fin (Module.finrank ℝ L) => (b i : Fin n → ℝ)) ∪
      Set.range (fun i : Fin (Module.finrank ℝ L) => -(b i : Fin n → ℝ))
  have hSLfinite : Set.Finite SL := by
    have h1 :
        Set.Finite (Set.range (fun i : Fin (Module.finrank ℝ L) => (b i : Fin n → ℝ))) := by
      simpa using (Set.finite_range (fun i : Fin (Module.finrank ℝ L) => (b i : Fin n → ℝ)))
    have h2 :
        Set.Finite (Set.range (fun i : Fin (Module.finrank ℝ L) => -(b i : Fin n → ℝ))) := by
      simpa using (Set.finite_range (fun i : Fin (Module.finrank ℝ L) => -(b i : Fin n → ℝ)))
    exact h1.union h2
  have hSLsubset : SL ⊆ (L : Set _) := by
    intro x hx
    rcases hx with hx | hx
    · rcases hx with ⟨i, rfl⟩
      exact (b i).property
    · rcases hx with ⟨i, rfl⟩
      exact (Submodule.neg_mem L (b i).property)
  have hcone : IsConvexCone n (cone n SL) := by
    rw [cone_eq_pointedConeHull]
    exact ⟨fun _ hx _ ht => (PointedCone.hull ℝ SL).smul_mem ht.le hx,
      (PointedCone.hull ℝ SL).convex⟩
  have hadd :
      ∀ x ∈ cone n SL, ∀ y ∈ cone n SL, x + y ∈ cone n SL :=
    isConvexCone_add_closed n (cone n SL) hcone
  have h0cone : (0 : Fin n → ℝ) ∈ cone n SL := by
    have h0ray : (0 : Fin n → ℝ) ∈ ray n SL := by
      change (0 : Fin n → ℝ) ∈ Set.insert 0 (rayNonneg n SL)
      exact (Set.mem_insert_iff).2 (Or.inl rfl)
    simpa [cone] using (subset_convexHull (𝕜:=ℝ) (s:=ray n SL)) h0ray
  have hLsubset : (L : Set _) ⊆ cone n SL := by
    intro x hx
    let xL : L := ⟨x, hx⟩
    have hxrepr :
        Finset.sum Finset.univ (fun i : Fin (Module.finrank ℝ L) =>
          (b.repr xL) i • (b i : L)) = xL := by
      simpa using (b.sum_repr xL)
    have hxrepr' :
        (∑ i : Fin (Module.finrank ℝ L), (b.repr xL) i • (b i : Fin n → ℝ)) = x := by
      have hcoe :
          (∑ i : Fin (Module.finrank ℝ L), (b.repr xL) i • (b i : Fin n → ℝ)) =
            ((∑ i : Fin (Module.finrank ℝ L), (b.repr xL) i • b i : L) : Fin n → ℝ) := by
        simpa [Submodule.coe_smul] using
          (Submodule.coe_sum (s := Finset.univ)
            (x := fun i : Fin (Module.finrank ℝ L) => (b.repr xL) i • b i)).symm
      have hxrepr'' :
          ((∑ i : Fin (Module.finrank ℝ L), (b.repr xL) i • b i : L) : Fin n → ℝ) = x := by
        have hxrepr''' := congrArg (fun z : L => (z : Fin n → ℝ)) hxrepr
        simpa [xL] using hxrepr'''
      simpa [hcoe] using hxrepr''
    have hterm :
        ∀ i : Fin (Module.finrank ℝ L), (b.repr xL) i • (b i : Fin n → ℝ) ∈ cone n SL := by
      intro i
      by_cases hci : 0 ≤ (b.repr xL) i
      · rcases lt_or_eq_of_le hci with hpos | hzero
        · have hmem : (b i : Fin n → ℝ) ∈ cone n SL := by
            have hb : (b i : Fin n → ℝ) ∈ SL := by
              left
              exact ⟨i, rfl⟩
            have hray : (b i : Fin n → ℝ) ∈ ray n SL := by
              have hray' : (b i : Fin n → ℝ) ∈ rayNonneg n SL := by
                refine ⟨b i, hb, 1, ?_, ?_⟩
                · norm_num
                · simp
              exact (Set.mem_insert_iff).2 (Or.inr hray')
            simpa [cone] using (subset_convexHull (𝕜:=ℝ) (s:=ray n SL)) hray
          exact hcone.1 (b i : Fin n → ℝ) hmem (b.repr xL i) hpos
        · have hzero' : (b.repr xL) i = 0 := by
            simpa [eq_comm] using hzero
          simpa [hzero'] using h0cone
      · have hneg : (b.repr xL) i < 0 := lt_of_not_ge hci
        have hpos : 0 < -(b.repr xL) i := by linarith
        have hmem : (-(b i : Fin n → ℝ)) ∈ cone n SL := by
          have hb : (-(b i : Fin n → ℝ)) ∈ SL := by
            right
            exact ⟨i, rfl⟩
          have hray : (-(b i : Fin n → ℝ)) ∈ ray n SL := by
            have hray' : (-(b i : Fin n → ℝ)) ∈ rayNonneg n SL := by
              refine ⟨-(b i : Fin n → ℝ), hb, 1, ?_, ?_⟩
              · norm_num
              · simp
            exact (Set.mem_insert_iff).2 (Or.inr hray')
          simpa [cone] using (subset_convexHull (𝕜:=ℝ) (s:=ray n SL)) hray
        have hsmul :
            (-(b.repr xL) i) • (-(b i : Fin n → ℝ)) ∈ cone n SL :=
          hcone.1 (-(b i : Fin n → ℝ)) hmem (-(b.repr xL) i) hpos
        have hterm_eq :
            (-(b.repr xL) i) • (-(b i : Fin n → ℝ)) =
              (b.repr xL) i • (b i : Fin n → ℝ) := by
          calc
            (-(b.repr xL) i) • (-(b i : Fin n → ℝ)) =
                -((-(b.repr xL) i) • (b i : Fin n → ℝ)) := by
                  simp [smul_neg]
            _ = -(-(b.repr xL i) • (b i : Fin n → ℝ)) := by
                  simp [neg_smul]
            _ = (b.repr xL) i • (b i : Fin n → ℝ) := by simp
        simpa [hterm_eq] using hsmul
    have hsum :
        ∀ s : Finset (Fin (Module.finrank ℝ L)),
          (Finset.sum s (fun i => (b.repr xL) i • (b i : Fin n → ℝ))) ∈ cone n SL := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simpa using h0cone
      · intro a s ha hs
        have ha' : (b.repr xL) a • (b a : Fin n → ℝ) ∈ cone n SL := hterm a
        have hs' :
            (Finset.sum s (fun i => (b.repr xL) i • (b i : Fin n → ℝ))) ∈ cone n SL := hs
        have hsum' :
            (b.repr xL) a • (b a : Fin n → ℝ) +
              (Finset.sum s (fun i => (b.repr xL) i • (b i : Fin n → ℝ))) ∈ cone n SL :=
          hadd ((b.repr xL) a • (b a : Fin n → ℝ)) ha'
            (Finset.sum s (fun i => (b.repr xL) i • (b i : Fin n → ℝ))) hs'
        simpa [Finset.sum_insert, ha, add_comm, add_left_comm, add_assoc] using hsum'
    have hxmem :
        (∑ i : Fin (Module.finrank ℝ L), (b.repr xL) i • (b i : Fin n → ℝ)) ∈ cone n SL := by
      simpa using (hsum Finset.univ)
    simpa [hxrepr'] using hxmem
  exact ⟨SL, hSLfinite, hSLsubset, hLsubset⟩
