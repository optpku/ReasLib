/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.AffineSubspace.Direction
public import ReasLib.LinearAlgebra.Matrix.DotProduct
public import ReasLib.LinearAlgebra.Matrix.Rank
public import ReasLib.Optimization.Constraints.ExposedFace.Facet
public import ReasLib.Optimization.LinearProgramming
public import Mathlib.Data.Set.Card
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal representations of polyhedra

In a minimal representation, independent equality rows describe the affine
hull and inequality rows correspond bijectively to the facets. For a nonempty
polyhedron, the number of equalities is its affine codimension.

Two minimal representations of the same nonempty polyhedron have equivalent
equality systems. After matching inequality rows by their facets, the
corresponding inequalities differ by positive scaling and the addition of
linear combinations of the equalities.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.9.
-/

open scoped BigOperators Matrix

public section

/-- A minimal representation of `P` is a mixed equality/inequality system whose equation rows cut
out `affineSpan ℝ P` with full row rank and whose inequality rows are in bijection with the facets
of `P`. -/
structure is_minimal_representation
    {n meq mineq : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meq) (Fin n) ℝ)
    (beq : Fin meq → ℝ)
    (Aineq : Matrix (Fin mineq) (Fin n) ℝ)
    (bineq : Fin mineq → ℝ) : Prop where
  /-- The mixed system represents `P`. -/
  eq_polyhedron : P = mixed_constraint_polyhedron Aineq bineq Aeq beq
  /-- The equality subsystem cuts out the affine hull of `P`. -/
  eq_affine_hull :
    (affineSpan ℝ P : Set (Fin n → ℝ)) = {x : Fin n → ℝ | Aeq *ᵥ x = beq}
  /-- The equality matrix has full row rank, so no equation is redundant. -/
  full_row_rank : Aeq.rank = meq
  /-- Every inequality row defines a facet of `P`. -/
  row_is_facet (i : Fin mineq) : is_facet P (face_set P (Aineq i) (bineq i))
  /-- Every facet of `P` is defined by a unique inequality row. -/
  facets_exhausted (F : Set (Fin n → ℝ)) (hF : is_facet P F) :
    ∃! i : Fin mineq, F = face_set P (Aineq i) (bineq i)

namespace is_minimal_representation

variable {n meq mineq : ℕ}
variable {P : Set (Fin n → ℝ)}
variable {Aeq : Matrix (Fin meq) (Fin n) ℝ}
variable {beq : Fin meq → ℝ}
variable {Aineq : Matrix (Fin mineq) (Fin n) ℝ}
variable {bineq : Fin mineq → ℝ}

/-- Every facet of `P` occurs among the inequality rows of a minimal representation. -/
theorem facet_surjective
    (hmin : is_minimal_representation P Aeq beq Aineq bineq)
    (F : Set (Fin n → ℝ))
    (hF : is_facet P F) :
    ∃ i : Fin mineq, F = face_set P (Aineq i) (bineq i) := by
  exact (hmin.facets_exhausted F hF).exists

/-- Distinct inequality rows of a minimal representation cut out distinct facets. -/
theorem facet_injective
    (hmin : is_minimal_representation P Aeq beq Aineq bineq) :
    Function.Injective (fun i : Fin mineq ↦ face_set P (Aineq i) (bineq i)) := by
  intro i j hij
  obtain ⟨k, hk, hk_unique⟩ :=
    hmin.facets_exhausted (face_set P (Aineq i) (bineq i)) (hmin.row_is_facet i)
  have hki : i = k := hk_unique i rfl
  have hkj : j = k := hk_unique j hij
  exact hki.trans hkj.symm

/-- The inequality rows of a minimal representation index the facets of its polyhedron.
The image of a row is its equality section in the polyhedron. -/
@[expose] noncomputable def facetEquiv
    (hmin : is_minimal_representation P Aeq beq Aineq bineq) :
    Fin mineq ≃ {F : Set (Fin n → ℝ) // is_facet P F} :=
  Equiv.ofBijective
    (fun i ↦ ⟨face_set P (Aineq i) (bineq i), hmin.row_is_facet i⟩) <| by
      constructor
      · intro i j h
        exact hmin.facet_injective (congrArg Subtype.val h)
      · intro F
        obtain ⟨i, hi⟩ := hmin.facet_surjective F.val F.property
        exact ⟨i, Subtype.ext hi.symm⟩

/-- A mixed system representing `P` is minimal if its equality rows have full rank and cut out
the affine hull of `P`, and its inequality rows index the facets via their equality sections. -/
def ofFacetEquiv
    (hP : P = mixed_constraint_polyhedron Aineq bineq Aeq beq)
    (hAff : (affineSpan ℝ P : Set (Fin n → ℝ)) = {x : Fin n → ℝ | Aeq *ᵥ x = beq})
    (hRank : Aeq.rank = meq)
    (e : Fin mineq ≃ {F : Set (Fin n → ℝ) // is_facet P F})
    (he : ∀ i, (e i).val = face_set P (Aineq i) (bineq i)) :
    is_minimal_representation P Aeq beq Aineq bineq where
  eq_polyhedron := hP
  eq_affine_hull := hAff
  full_row_rank := hRank
  row_is_facet i := he i ▸ (e i).property
  facets_exhausted F hF := by
    let facet : {G : Set (Fin n → ℝ) // is_facet P G} := ⟨F, hF⟩
    let i := e.symm facet
    have hi : e i = facet := e.apply_symm_apply facet
    refine ⟨i, (congrArg Subtype.val hi).symm.trans (he i), ?_⟩
    intro j hj
    have hj' : e j = facet := Subtype.ext ((he j).trans hj.symm)
    exact e.injective (hj'.trans hi.symm)

end is_minimal_representation

/-- The facets of a minimal representation are exactly the range of its rowwise face map. -/
lemma facets_eq_row_face_range
    {n meq mineq : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meq) (Fin n) ℝ)
    (beq : Fin meq → ℝ)
    (Aineq : Matrix (Fin mineq) (Fin n) ℝ)
    (bineq : Fin mineq → ℝ)
    (hmin : is_minimal_representation P Aeq beq Aineq bineq) :
    {F : Set (Fin n → ℝ) | is_facet P F} =
      Set.range (fun i : Fin mineq ↦ face_set P (Aineq i) (bineq i)) := by
  ext F
  constructor
  · intro hF
    rcases hmin.facet_surjective F hF with ⟨i, rfl⟩
    exact Set.mem_range_self i
  · rintro ⟨i, rfl⟩
    exact hmin.row_is_facet i

/-- The number of equality rows in a minimal representation of a nonempty polyhedron is its
affine codimension. -/
theorem minimal_representation_eq_rows_count
    {n meqA mineqA : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meqA) (Fin n) ℝ)
    (beq : Fin meqA → ℝ)
    (Aineq : Matrix (Fin mineqA) (Fin n) ℝ)
    (bineq : Fin mineqA → ℝ)
    (hP_nonempty : P.Nonempty)
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq) :
    meqA = n - Module.finrank ℝ (affineSpan ℝ P).direction := by
  rcases hP_nonempty with ⟨x0, hx0⟩
  have hdir :
      (affineSpan ℝ P).direction = LinearMap.ker Aeq.mulVecLin :=
    affine_hull_direction_eq_matrix_kernel_of_eq_system P Aeq beq x0 hx0 hAmin.eq_affine_hull
  have hker :
      Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) = n - Aeq.rank := by
    simpa using finrank_matrix_kernel_eq_card_sub_rank Aeq
  have hsum' : n = Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) + Aeq.rank := by
    exact (Nat.sub_eq_iff_eq_add (Matrix.rank_le_width Aeq)).mp hker.symm
  have hsum : Aeq.rank + Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) = n := by
    omega
  have hrank :
      Aeq.rank = n - Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) := by
    have hfin_le : Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) ≤ n := by
      rw [hker]
      exact Nat.sub_le _ _
    exact ((Nat.sub_eq_iff_eq_add hfin_le).mpr (by simpa [add_comm] using hsum.symm)).symm
  -- The affine-hull description and the full-row-rank hypothesis identify the equality count.
  calc
    meqA = Aeq.rank := hAmin.full_row_rank.symm
    _ = n - Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) := hrank
    _ = n - Module.finrank ℝ (affineSpan ℝ P).direction := by rw [hdir]

namespace is_minimal_representation

/-- If a mixed equality and inequality system is a minimal representation of its nonempty
solution polyhedron, the rank of its equality matrix equals the ambient dimension minus the
affine dimension of that polyhedron. -/
theorem rank_eq_affine_codim
    {n meq mineq : ℕ}
    (Aeq : Matrix (Fin meq) (Fin n) ℝ)
    (beq : Fin meq → ℝ)
    (Aineq : Matrix (Fin mineq) (Fin n) ℝ)
    (bineq : Fin mineq → ℝ)
    (hP_nonempty : Set.Nonempty (mixed_constraint_polyhedron Aineq bineq Aeq beq))
    (hmin : is_minimal_representation
      (mixed_constraint_polyhedron Aineq bineq Aeq beq) Aeq beq Aineq bineq) :
    Aeq.rank = n - Module.finrank ℝ
      (affineSpan ℝ (mixed_constraint_polyhedron Aineq bineq Aeq beq)).direction := by
  let P := mixed_constraint_polyhedron Aineq bineq Aeq beq
  calc
    Aeq.rank = meq := hmin.full_row_rank
    _ = n - Module.finrank ℝ (affineSpan ℝ P).direction :=
      minimal_representation_eq_rows_count P Aeq beq Aineq bineq hP_nonempty hmin

end is_minimal_representation

/-- For two minimal representations of the same nonempty polyhedron, each equality row of the
second system is a linear combination of the equality rows of the first, with the same
coefficients giving the right-hand side. -/
theorem minimal_representation_eq_rows_linear_combination
    {n meqA mineqA meqC mineqC : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meqA) (Fin n) ℝ)
    (beq : Fin meqA → ℝ)
    (Aineq : Matrix (Fin mineqA) (Fin n) ℝ)
    (bineq : Fin mineqA → ℝ)
    (Ceq : Matrix (Fin meqC) (Fin n) ℝ)
    (deq : Fin meqC → ℝ)
    (Cineq : Matrix (Fin mineqC) (Fin n) ℝ)
    (dineq : Fin mineqC → ℝ)
    (hP_nonempty : P.Nonempty)
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq)
    (hCmin : is_minimal_representation P Ceq deq Cineq dineq)
    (i : Fin meqC) :
    ∃ u : Fin meqA → ℝ, u ᵥ* Aeq = Ceq i ∧ u ⬝ᵥ beq = deq i := by
  rcases hP_nonempty with ⟨x0, hx0P⟩
  have hx0_mixedA : x0 ∈ mixed_constraint_polyhedron Aineq bineq Aeq beq := by
    simpa [hAmin.eq_polyhedron] using hx0P
  have hx0_aff : x0 ∈ affineSpan ℝ P := subset_affineSpan ℝ P hx0P
  have hx0_Aeq : Aeq *ᵥ x0 = beq := by
    change x0 ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hx0_aff
    have hx0_eq_set :
        x0 ∈ ({x : Fin n → ℝ | Aeq *ᵥ x = beq} : Set (Fin n → ℝ)) := by
      rwa [hAmin.eq_affine_hull] at hx0_aff
    exact hx0_eq_set
  have hx0_Ceq : Ceq *ᵥ x0 = deq := by
    change x0 ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hx0_aff
    have hx0_eq_set :
        x0 ∈ ({x : Fin n → ℝ | Ceq *ᵥ x = deq} : Set (Fin n → ℝ)) := by
      rwa [hCmin.eq_affine_hull] at hx0_aff
    exact hx0_eq_set
  have hvalid :
      is_valid_inequality (mixed_constraint_polyhedron Aineq bineq Aeq beq) (Ceq i) (deq i) := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    have hxP : x ∈ P := by
      simpa [hAmin.eq_polyhedron] using hx
    have hxAff : x ∈ affineSpan ℝ P := subset_affineSpan ℝ P hxP
    have hxEq : Ceq *ᵥ x = deq := by
      change x ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hxAff
      have hxEq_set :
          x ∈ ({x : Fin n → ℝ | Ceq *ᵥ x = deq} : Set (Fin n → ℝ)) := by
        rwa [hCmin.eq_affine_hull] at hxAff
      exact hxEq_set
    exact le_of_eq (congrFun hxEq i)
  obtain ⟨u, v, hu_nonneg, hrow, hδ⟩ :=
    (valid_inequality_iff_exists_mixed_row_multiplier
      Aineq bineq Aeq beq (Ceq i) (deq i) ⟨x0, hx0_mixedA⟩).mp hvalid
  have hu_zero : u = 0 := by
    funext r
    by_cases hr_pos : 0 < u r
    · exfalso
      have hr_eq_all : ∀ {x : Fin n → ℝ}, x ∈ P → (Aineq *ᵥ x) r = bineq r := by
        intro x hxP
        have hxMixed : x ∈ mixed_constraint_polyhedron Aineq bineq Aeq beq := by
          simpa [hAmin.eq_polyhedron] using hxP
        have hxIneq := ((mem_mixed_constraint_polyhedron Aineq bineq Aeq beq x).mp hxMixed).1
        have hxAff : x ∈ affineSpan ℝ P := subset_affineSpan ℝ P hxP
        have hxAeq : Aeq *ᵥ x = beq := by
          change x ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hxAff
          have hxEq_set :
              x ∈ ({x : Fin n → ℝ | Aeq *ᵥ x = beq} : Set (Fin n → ℝ)) := by
            rwa [hAmin.eq_affine_hull] at hxAff
          exact hxEq_set
        have hxCeq : Ceq *ᵥ x = deq := by
          change x ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hxAff
          have hxEq_set :
              x ∈ ({x : Fin n → ℝ | Ceq *ᵥ x = deq} : Set (Fin n → ℝ)) := by
            rwa [hCmin.eq_affine_hull] at hxAff
          exact hxEq_set
        have hEval :
            u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ beq = deq i := by
          have hu_eval :
              u ⬝ᵥ (Aineq *ᵥ x) = (u ᵥ* Aineq) ⬝ᵥ x := by
            exact Matrix.dotProduct_mulVec u Aineq x
          have hv_eval :
              v ⬝ᵥ (Aeq *ᵥ x) = (v ᵥ* Aeq) ⬝ᵥ x := by
            exact Matrix.dotProduct_mulVec v Aeq x
          calc
            u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ beq
                = u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ (Aeq *ᵥ x) := by rw [hxAeq]
            _ = ((u ᵥ* Aineq) ⬝ᵥ x) + ((v ᵥ* Aeq) ⬝ᵥ x) := by rw [hu_eval, hv_eval]
            _ = (u ᵥ* Aineq + v ᵥ* Aeq) ⬝ᵥ x := by
                  rw [add_dotProduct]
            _ = Ceq i ⬝ᵥ x := by rw [hrow]
            _ = deq i := congrFun hxCeq i
        have hEval_le :
            u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ beq ≤ u ⬝ᵥ bineq + v ⬝ᵥ beq := by
          gcongr
          exact dotProduct_le_dotProduct_of_nonneg_left hxIneq hu_nonneg
        have hdot_eq : u ⬝ᵥ (Aineq *ᵥ x) = u ⬝ᵥ bineq := by
          linarith
        have hdef_zero :
            u ⬝ᵥ (fun s : Fin mineqA ↦ bineq s - (Aineq *ᵥ x) s) = 0 := by
          calc
            u ⬝ᵥ (fun s : Fin mineqA ↦ bineq s - (Aineq *ᵥ x) s)
                = u ⬝ᵥ bineq - u ⬝ᵥ (Aineq *ᵥ x) := by
                    simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
            _ = 0 := by rw [hdot_eq, sub_self]
        exact
          eq_of_positive_dotProduct_sub_eq_zero
            u (Aineq *ᵥ x) bineq hu_nonneg hxIneq hdef_zero hr_pos
      have hface_eq : face_set P (Aineq r) (bineq r) = P := by
        ext x
        constructor
        · intro hxFace
          exact (mem_face_set_iff.mp hxFace).1
        · intro hxP
          exact (mem_face_set_iff).2 ⟨hxP, hr_eq_all hxP⟩
      exact
        (is_proper_face_iff.mp (is_facet_to_is_proper_face (hAmin.row_is_facet r))).2.2.ne
          hface_eq
    · exact le_antisymm (le_of_not_gt hr_pos) (hu_nonneg r)
  refine ⟨v, ?_, ?_⟩
  · -- Once every inequality multiplier vanishes, only the equality-row combination remains.
    simpa [hu_zero] using hrow
  · -- Evaluate the row identity at a feasible point to upgrade the scalar inequality to equality.
    have hv_eval :
        v ⬝ᵥ beq = deq i := by
      have hvAeq :
          v ⬝ᵥ (Aeq *ᵥ x0) = (v ᵥ* Aeq) ⬝ᵥ x0 := by
        exact Matrix.dotProduct_mulVec v Aeq x0
      calc
        v ⬝ᵥ beq = v ⬝ᵥ (Aeq *ᵥ x0) := by rw [hx0_Aeq]
        _ = (v ᵥ* Aeq) ⬝ᵥ x0 := hvAeq
        _ = Ceq i ⬝ᵥ x0 := by simpa [hu_zero] using congrArg (fun w ↦ w ⬝ᵥ x0) hrow
        _ = deq i := congrFun hx0_Ceq i
    exact hv_eval

/-- A minimal representation has as many inequality rows as the polyhedron has facets. -/
theorem minimal_representation_facet_rows_count
    {n meqA mineqA : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meqA) (Fin n) ℝ)
    (beq : Fin meqA → ℝ)
    (Aineq : Matrix (Fin mineqA) (Fin n) ℝ)
    (bineq : Fin mineqA → ℝ)
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq) :
    mineqA = {F : Set (Fin n → ℝ) | is_facet P F}.ncard := by
  calc
    mineqA = Nat.card (Fin mineqA) := (Nat.card_fin mineqA).symm
    _ = Nat.card {F : Set (Fin n → ℝ) // is_facet P F} :=
      Nat.card_congr hAmin.facetEquiv
    _ = {F : Set (Fin n → ℝ) | is_facet P F}.ncard := Nat.card_coe_set_eq _

/-- Every point of a polyhedron satisfies the equality subsystem of its minimal representation. -/
lemma eq_rows_eq_of_mem_minimal_representation
    {n meq mineq : ℕ}
    {P : Set (Fin n → ℝ)}
    {Aeq : Matrix (Fin meq) (Fin n) ℝ}
    {beq : Fin meq → ℝ}
    {Aineq : Matrix (Fin mineq) (Fin n) ℝ}
    {bineq : Fin mineq → ℝ}
    (hmin : is_minimal_representation P Aeq beq Aineq bineq)
    {x : Fin n → ℝ}
    (hx : x ∈ P) :
    Aeq *ᵥ x = beq := by
  -- Any point of `P` lies in `affineSpan ℝ P`, so the affine-hull presentation gives the
  -- equality rows immediately.
  have hx_aff : x ∈ affineSpan ℝ P := subset_affineSpan ℝ P hx
  change x ∈ (affineSpan ℝ P : Set (Fin n → ℝ)) at hx_aff
  have hx_eq :
      x ∈ ({y : Fin n → ℝ | Aeq *ᵥ y = beq} : Set (Fin n → ℝ)) := by
    rwa [hmin.eq_affine_hull] at hx_aff
  exact hx_eq

/-- On a matched facet, every inequality row with positive weight in a mixed certificate
is tight at each point of that facet. -/
lemma same_facet_certificate_positive_support_tight
    {n meqA mineqA mineqC : ℕ}
    {P : Set (Fin n → ℝ)}
    {Aeq : Matrix (Fin meqA) (Fin n) ℝ}
    {beq : Fin meqA → ℝ}
    {Aineq : Matrix (Fin mineqA) (Fin n) ℝ}
    {bineq : Fin mineqA → ℝ}
    {Cineq : Matrix (Fin mineqC) (Fin n) ℝ}
    {dineq : Fin mineqC → ℝ}
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq)
    {j : Fin mineqA}
    {k : Fin mineqC}
    {u : Fin mineqA → ℝ}
    {v : Fin meqA → ℝ}
    (hu_nonneg : 0 ≤ u)
    (hrow : u ᵥ* Aineq + v ᵥ* Aeq = Cineq k)
    (hδ : u ⬝ᵥ bineq + v ⬝ᵥ beq ≤ dineq k)
    (hface_eq : face_set P (Aineq j) (bineq j) = face_set P (Cineq k) (dineq k))
    {x : Fin n → ℝ}
    (hx_face : x ∈ face_set P (Aineq j) (bineq j))
    {r : Fin mineqA}
    (hr : 0 < u r) :
    (Aineq *ᵥ x) r = bineq r := by
  have hxP : x ∈ P := (mem_face_set_iff.mp hx_face).1
  have hxMixedA : x ∈ mixed_constraint_polyhedron Aineq bineq Aeq beq := by
    simpa [hAmin.eq_polyhedron] using hxP
  have hxIneq := ((mem_mixed_constraint_polyhedron Aineq bineq Aeq beq x).mp hxMixedA).1
  have hxAeq : Aeq *ᵥ x = beq := eq_rows_eq_of_mem_minimal_representation hAmin hxP
  have hxC_face : x ∈ face_set P (Cineq k) (dineq k) := by
    simpa [hface_eq] using hx_face
  have hxCeq : Cineq k ⬝ᵥ x = dineq k := (mem_face_set_iff.mp hxC_face).2
  have hEval :
      u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ beq = dineq k := by
    -- Evaluating the certificate on a point of the matched facet removes the equality block and
    -- identifies the `C`-row value with `dineq k`.
    calc
      u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ beq
          = u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ (Aeq *ᵥ x) := by rw [hxAeq]
      _ = ((u ᵥ* Aineq) ⬝ᵥ x) + ((v ᵥ* Aeq) ⬝ᵥ x) := by
            rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
      _ = (u ᵥ* Aineq + v ᵥ* Aeq) ⬝ᵥ x := by rw [add_dotProduct]
      _ = Cineq k ⬝ᵥ x := by rw [hrow]
      _ = dineq k := hxCeq
  have hEval_le :
      u ⬝ᵥ (Aineq *ᵥ x) + v ⬝ᵥ beq ≤ u ⬝ᵥ bineq + v ⬝ᵥ beq := by
    gcongr
    exact dotProduct_le_dotProduct_of_nonneg_left hxIneq hu_nonneg
  have hdot_eq : u ⬝ᵥ (Aineq *ᵥ x) = u ⬝ᵥ bineq := by
    linarith
  have hslack_zero :
      u ⬝ᵥ (fun s : Fin mineqA ↦ bineq s - (Aineq *ᵥ x) s) = 0 := by
    -- The weighted slack vanishes because the matched-facet point attains the certificate bound.
    calc
      u ⬝ᵥ (fun s : Fin mineqA ↦ bineq s - (Aineq *ᵥ x) s)
          = u ⬝ᵥ bineq - u ⬝ᵥ (Aineq *ᵥ x) := by
              simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
      _ = 0 := by rw [hdot_eq, sub_self]
  exact
    eq_of_positive_dotProduct_sub_eq_zero
      u (Aineq *ᵥ x) bineq hu_nonneg hxIneq hslack_zero hr

/-- In a mixed certificate for two rows defining the same facet, any positive inequality weight
occurs at the row defining that facet in the first minimal representation. -/
lemma positive_support_row_eq_anchor_of_same_facet_certificate
    {n meqA mineqA mineqC : ℕ}
    {P : Set (Fin n → ℝ)}
    {Aeq : Matrix (Fin meqA) (Fin n) ℝ}
    {beq : Fin meqA → ℝ}
    {Aineq : Matrix (Fin mineqA) (Fin n) ℝ}
    {bineq : Fin mineqA → ℝ}
    {Cineq : Matrix (Fin mineqC) (Fin n) ℝ}
    {dineq : Fin mineqC → ℝ}
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq)
    {j : Fin mineqA}
    {k : Fin mineqC}
    {u : Fin mineqA → ℝ}
    {v : Fin meqA → ℝ}
    (hu_nonneg : 0 ≤ u)
    (hrow : u ᵥ* Aineq + v ᵥ* Aeq = Cineq k)
    (hδ : u ⬝ᵥ bineq + v ⬝ᵥ beq ≤ dineq k)
    (hface_eq : face_set P (Aineq j) (bineq j) = face_set P (Cineq k) (dineq k))
    {r : Fin mineqA}
    (hr : 0 < u r) :
    r = j := by
  have hsubset :
      face_set P (Aineq j) (bineq j) ⊆ face_set P (Aineq r) (bineq r) := by
    intro x hx
    refine (mem_face_set_iff).2 ?_
    refine ⟨(mem_face_set_iff.mp hx).1, ?_⟩
    exact same_facet_certificate_positive_support_tight hAmin hu_nonneg hrow hδ hface_eq hx hr
  -- First prove rowwise tightness on the matched facet, then use facet
  -- maximality to collapse the entire positive support to the anchor row.
  have hface_r_eq :
      face_set P (Aineq r) (bineq r) = face_set P (Aineq j) (bineq j) :=
    is_facet_maximal
      (hAmin.row_is_facet j)
      (is_facet_to_is_proper_face (hAmin.row_is_facet r))
      hsubset
  exact (is_minimal_representation.facet_injective hAmin) hface_r_eq

/-- When two rows of minimal representations define the same facet, the second row and its bound
are obtained by positively scaling the first and adding a linear combination of equality rows
and their right-hand sides. -/
lemma same_facet_certificate_eq_pos_smul_add_equalities
    {n meqA mineqA meqC mineqC : ℕ}
    {P : Set (Fin n → ℝ)}
    {Aeq : Matrix (Fin meqA) (Fin n) ℝ}
    {beq : Fin meqA → ℝ}
    {Aineq : Matrix (Fin mineqA) (Fin n) ℝ}
    {bineq : Fin mineqA → ℝ}
    {Ceq : Matrix (Fin meqC) (Fin n) ℝ}
    {deq : Fin meqC → ℝ}
    {Cineq : Matrix (Fin mineqC) (Fin n) ℝ}
    {dineq : Fin mineqC → ℝ}
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq)
    (hCmin : is_minimal_representation P Ceq deq Cineq dineq)
    {j : Fin mineqA}
    {k : Fin mineqC}
    (hface_eq : face_set P (Aineq j) (bineq j) = face_set P (Cineq k) (dineq k)) :
    ∃ lam : ℝ,
      0 < lam ∧
        ∃ uEq : Fin meqA → ℝ,
          (Cineq k, dineq k) =
            (lam • Aineq j + uEq ᵥ* Aeq, lam * bineq j + uEq ⬝ᵥ beq) := by
  rcases (is_proper_face_iff.mp (is_facet_to_is_proper_face (hAmin.row_is_facet j))).2.1 with
    ⟨xF, hxF⟩
  have hxF_P : xF ∈ P := (mem_face_set_iff.mp hxF).1
  have hxF_mixedA : xF ∈ mixed_constraint_polyhedron Aineq bineq Aeq beq := by
    simpa [hAmin.eq_polyhedron] using hxF_P
  have hvalid_Crow :
      is_valid_inequality (mixed_constraint_polyhedron Aineq bineq Aeq beq) (Cineq k) (dineq k) :=
    by
      apply is_valid_inequality_iff.mpr
      intro x hx
      have hxP : x ∈ P := by
        simpa [hAmin.eq_polyhedron] using hx
      have hxMixedC : x ∈ mixed_constraint_polyhedron Cineq dineq Ceq deq := by
        simpa [hCmin.eq_polyhedron] using hxP
      exact ((mem_mixed_constraint_polyhedron Cineq dineq Ceq deq x).mp hxMixedC).1 k
  obtain ⟨u, v, hu_nonneg, hrow, hδ⟩ :=
    (valid_inequality_iff_exists_mixed_row_multiplier
      Aineq bineq Aeq beq (Cineq k) (dineq k) ⟨xF, hxF_mixedA⟩).mp hvalid_Crow
  let lam : ℝ := u j
  have hu_zero_of_ne : ∀ r : Fin mineqA, r ≠ j → u r = 0 := by
    intro r hr_ne
    have hnot_pos : ¬ 0 < u r := by
      intro hr_pos
      exact hr_ne
        (positive_support_row_eq_anchor_of_same_facet_certificate
          hAmin hu_nonneg hrow hδ hface_eq hr_pos)
    exact le_antisymm (le_of_not_gt hnot_pos) (hu_nonneg r)
  have hcollapse_row : u ᵥ* Aineq = lam • Aineq j := by
    -- Once every off-anchor coefficient is zero, the mixed row combination collapses to the
    -- single anchor row `j`.
    calc
      u ᵥ* Aineq = ∑ r : Fin mineqA, u r • Aineq r := Matrix.vecMul_eq_sum u Aineq
      _ = u j • Aineq j := by
            classical
            refine Finset.sum_eq_single j ?_ ?_
            · intro r _hr hr_ne
              simp [hu_zero_of_ne r hr_ne]
            · simp
      _ = lam • Aineq j := by rfl
  have hCineq_eq : Cineq k = lam • Aineq j + v ᵥ* Aeq := by
    -- Replacing the inequality multiplier by its collapsed form yields the row identity.
    calc
      Cineq k = u ᵥ* Aineq + v ᵥ* Aeq := by symm; exact hrow
      _ = lam • Aineq j + v ᵥ* Aeq := by rw [hcollapse_row]
  have hxF_Aeq : Aeq *ᵥ xF = beq := eq_rows_eq_of_mem_minimal_representation hAmin hxF_P
  have hxF_Cface : xF ∈ face_set P (Cineq k) (dineq k) := by
    simpa [hface_eq] using hxF
  have hxF_anchor : Aineq j ⬝ᵥ xF = bineq j := (mem_face_set_iff.mp hxF).2
  have h_rhs_eq : dineq k = lam * bineq j + v ⬝ᵥ beq := by
    -- Evaluating the collapsed row identity on a point of the matched facet upgrades the
    -- certificate inequality to the desired equality on the right-hand side.
    calc
      dineq k = Cineq k ⬝ᵥ xF := (mem_face_set_iff.mp hxF_Cface).2.symm
      _ = (lam • Aineq j + v ᵥ* Aeq) ⬝ᵥ xF := by rw [hCineq_eq]
      _ = (lam • Aineq j) ⬝ᵥ xF + (v ᵥ* Aeq) ⬝ᵥ xF := by rw [add_dotProduct]
      _ = lam * (Aineq j ⬝ᵥ xF) + v ⬝ᵥ (Aeq *ᵥ xF) := by
            rw [← Matrix.dotProduct_mulVec]
            simp
      _ = lam * (Aineq j ⬝ᵥ xF) + v ⬝ᵥ beq := by rw [hxF_Aeq]
      _ = lam * bineq j + v ⬝ᵥ beq := by rw [hxF_anchor]
  have hface_ssubset : face_set P (Aineq j) (bineq j) ⊂ P :=
    (is_proper_face_iff.mp (is_facet_to_is_proper_face (hAmin.row_is_facet j))).2.2
  obtain ⟨xOut, hxOutP, hxOut_not_face⟩ := Set.exists_of_ssubset hface_ssubset
  have hxOut_mixedA : xOut ∈ mixed_constraint_polyhedron Aineq bineq Aeq beq := by
    simpa [hAmin.eq_polyhedron] using hxOutP
  have hxOut_mixedC : xOut ∈ mixed_constraint_polyhedron Cineq dineq Ceq deq := by
    simpa [hCmin.eq_polyhedron] using hxOutP
  have hxOut_Aeq : Aeq *ᵥ xOut = beq := eq_rows_eq_of_mem_minimal_representation hAmin hxOutP
  have hxOut_not_Cface : xOut ∉ face_set P (Cineq k) (dineq k) := by
    simpa [hface_eq] using hxOut_not_face
  have hxOut_Cle : Cineq k ⬝ᵥ xOut ≤ dineq k := by
    exact ((mem_mixed_constraint_polyhedron Cineq dineq Ceq deq xOut).mp hxOut_mixedC).1 k
  have hxOut_Clt : Cineq k ⬝ᵥ xOut < dineq k := by
    have hxOut_Cne : Cineq k ⬝ᵥ xOut ≠ dineq k := by
      intro hxEq
      exact hxOut_not_Cface ((mem_face_set_iff).2 ⟨hxOutP, hxEq⟩)
    exact lt_of_le_of_ne hxOut_Cle hxOut_Cne
  have hxOut_Ale : Aineq j ⬝ᵥ xOut ≤ bineq j := by
    exact ((mem_mixed_constraint_polyhedron Aineq bineq Aeq beq xOut).mp hxOut_mixedA).1 j
  have hxOut_Alt : Aineq j ⬝ᵥ xOut < bineq j := by
    have hxOut_Ane : Aineq j ⬝ᵥ xOut ≠ bineq j := by
      intro hxEq
      exact hxOut_not_face ((mem_face_set_iff).2 ⟨hxOutP, hxEq⟩)
    exact lt_of_le_of_ne hxOut_Ale hxOut_Ane
  have hgap_pos : 0 < bineq j - Aineq j ⬝ᵥ xOut := sub_pos.mpr hxOut_Alt
  have hC_out_eval :
      Cineq k ⬝ᵥ xOut = lam * (Aineq j ⬝ᵥ xOut) + v ⬝ᵥ beq := by
    calc
      Cineq k ⬝ᵥ xOut = (lam • Aineq j + v ᵥ* Aeq) ⬝ᵥ xOut := by rw [hCineq_eq]
      _ = (lam • Aineq j) ⬝ᵥ xOut + (v ᵥ* Aeq) ⬝ᵥ xOut := by rw [add_dotProduct]
      _ = lam * (Aineq j ⬝ᵥ xOut) + v ⬝ᵥ (Aeq *ᵥ xOut) := by
            rw [← Matrix.dotProduct_mulVec]
            simp
      _ = lam * (Aineq j ⬝ᵥ xOut) + v ⬝ᵥ beq := by rw [hxOut_Aeq]
  have hprod_eq :
      lam * (bineq j - Aineq j ⬝ᵥ xOut) = dineq k - Cineq k ⬝ᵥ xOut := by
    -- Comparing a point on the facet with a point strictly outside it isolates the anchor
    -- coefficient `lam`.
    calc
      lam * (bineq j - Aineq j ⬝ᵥ xOut)
          = (lam * bineq j + v ⬝ᵥ beq) - (lam * (Aineq j ⬝ᵥ xOut) + v ⬝ᵥ beq) := by
              ring
      _ = dineq k - Cineq k ⬝ᵥ xOut := by rw [h_rhs_eq, hC_out_eval]
  have hprod_pos : 0 < lam * (bineq j - Aineq j ⬝ᵥ xOut) := by
    rw [hprod_eq]
    linarith
  have hlam_pos : 0 < lam := by
    rw [mul_comm] at hprod_pos
    exact pos_of_mul_pos_right hprod_pos hgap_pos.le
  refine ⟨lam, hlam_pos, v, ?_⟩
  exact Prod.ext hCineq_eq h_rhs_eq

/-- The inequality rows of two minimal representations of the same polyhedron correspond under
a permutation. Each matched row and bound in the second system are a positive scaling of the
first plus a linear combination of the first system's equality rows and their right-hand sides. -/
theorem minimal_representation_facet_rows_permutation_scaling_and_equalities
    {n meqA mineqA meqC mineqC : ℕ}
    (P : Set (Fin n → ℝ))
    (Aeq : Matrix (Fin meqA) (Fin n) ℝ)
    (beq : Fin meqA → ℝ)
    (Aineq : Matrix (Fin mineqA) (Fin n) ℝ)
    (bineq : Fin mineqA → ℝ)
    (Ceq : Matrix (Fin meqC) (Fin n) ℝ)
    (deq : Fin meqC → ℝ)
    (Cineq : Matrix (Fin mineqC) (Fin n) ℝ)
    (dineq : Fin mineqC → ℝ)
    (hAmin : is_minimal_representation P Aeq beq Aineq bineq)
    (hCmin : is_minimal_representation P Ceq deq Cineq dineq) :
    ∃ σ : Fin mineqA ≃ Fin mineqC,
      ∀ j : Fin mineqA,
        ∃ lam : ℝ,
          0 < lam ∧
            ∃ u : Fin meqA → ℝ,
              (Cineq (σ j), dineq (σ j)) =
                (lam • Aineq j + u ᵥ* Aeq, lam * bineq j + u ⬝ᵥ beq) := by
  let σ := hAmin.facetEquiv.trans hCmin.facetEquiv.symm
  refine ⟨σ, ?_⟩
  intro j
  have hmatch : hCmin.facetEquiv (σ j) = hAmin.facetEquiv j :=
    hCmin.facetEquiv.apply_symm_apply (hAmin.facetEquiv j)
  exact same_facet_certificate_eq_pos_smul_add_equalities hAmin hCmin
    (congrArg Subtype.val hmatch.symm)

/-- An equality certificate indexed by `Fin 0` contributes zero to both the scaled
inequality row and its scaled bound. -/
private lemma zero_equality_certificate_vanishes
    {n m : ℕ}
    (u : Fin 0 → ℝ)
    (lam : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m) :
    (lam • A j + u ᵥ* (0 : Matrix (Fin 0) (Fin n) ℝ),
        lam * b j + u ⬝ᵥ (0 : Fin 0 → ℝ)) =
      (lam • A j, lam * b j) := by
  -- Both certificate contributions are indexed by the empty type, so they simplify to zero.
  simp

/-- In two minimal inequality-only representations of the same full-dimensional polyhedron,
the facet rows correspond under a permutation. Each matched row and its bound are obtained
by multiplying the first row and bound by the same positive scalar. -/
theorem is_minimal_representation.exists_equiv_row_eq_pos_smul
    {n mA mC : ℕ}
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin mA) (Fin n) ℝ)
    (b : Fin mA → ℝ)
    (C : Matrix (Fin mC) (Fin n) ℝ)
    (d : Fin mC → ℝ)
    (hAmin :
      is_minimal_representation
        P
        (0 : Matrix (Fin 0) (Fin n) ℝ)
        (0 : Fin 0 → ℝ)
        A
        b)
    (hCmin :
      is_minimal_representation
        P
        (0 : Matrix (Fin 0) (Fin n) ℝ)
        (0 : Fin 0 → ℝ)
        C
        d) :
    ∃ σ : Fin mA ≃ Fin mC,
      ∀ j : Fin mA,
        ∃ lam : ℝ,
          0 < lam ∧
            (C (σ j), d (σ j)) = (lam • A j, lam * b j) := by
  -- Apply the mixed-system result with both equality systems indexed by `Fin 0`.
  obtain ⟨σ, hσ⟩ :=
    minimal_representation_facet_rows_permutation_scaling_and_equalities
      P
      (0 : Matrix (Fin 0) (Fin n) ℝ)
      (0 : Fin 0 → ℝ)
      A
      b
      (0 : Matrix (Fin 0) (Fin n) ℝ)
      (0 : Fin 0 → ℝ)
      C
      d
      hAmin
      hCmin
  refine ⟨σ, ?_⟩
  intro j
  -- Each matched inequality row comes with a positive scalar and an equality-row certificate.
  obtain ⟨lam, hlam_pos, u, hu⟩ := hσ j
  refine ⟨lam, hlam_pos, ?_⟩
  -- The equality-row certificate vanishes because the pure-inequality specialization has no
  -- equality rows at all.
  calc
    (C (σ j), d (σ j)) =
        (lam • A j + u ᵥ* (0 : Matrix (Fin 0) (Fin n) ℝ),
          lam * b j + u ⬝ᵥ (0 : Fin 0 → ℝ)) := hu
    _ = (lam • A j, lam * b j) := zero_equality_certificate_vanishes u lam A b j
