/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HalfspaceSystem
public import ReasLib.Analysis.Convex.Cone.VerticalHull
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import ReasLib.Analysis.Convex.HalfspaceCertificate
import ReasLib.Analysis.Convex.Cone.HalfspaceEpigraph
import ReasLib.Analysis.Convex.Cone.VerticalCombination
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite certificates for indexed linear inequalities

With nonempty feasible interior and a closed bounded coefficient range
excluding zero, a valid inequality is certified by a finitely supported
nonnegative row combination. The combination reproduces its normal and
has right-hand side at most its bound. For a homogeneous system in
dimension `n`, the certificate needs at most `n` rows.
-/

public section

open scoped BigOperators Matrix
open Topology

/-- A finitely supported nonnegative combination of the rows certifies validity of the
target inequality when its weighted normal equals the target normal and its weighted
right-hand side is at most the target bound. -/
lemma is_valid_inequality.of_nonneg_finsupp
    {I : Type*} {n : ℕ} (a₀ : Fin n → ℝ) (α₀ : ℝ)
    (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (l : I →₀ ℝ)
    (hl_nonneg : ∀ i : I, 0 ≤ l i)
    (hsum : l.sum (fun i c => c • a i) = a₀)
    (hscalar : l.sum (fun i c => c * α i) ≤ α₀) :
    ∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ α i) → dotProduct a₀ x ≤ α₀ := by
  intro x hx
  -- Multiply each indexed inequality by its nonnegative coefficient and sum over the support.
  have hweighted :
      Finset.sum l.support (fun i => l i * dotProduct (a i) x) ≤
        Finset.sum l.support (fun i => l i * α i) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hx i) (hl_nonneg i)
  have hdot :
      Finset.sum l.support (fun i => l i * dotProduct (a i) x) =
        dotProduct (l.sum (fun i c => c • a i)) x := by
    calc
      Finset.sum l.support (fun i => l i * dotProduct (a i) x)
          = Finset.sum l.support (fun i => dotProduct (l i • a i) x) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [smul_eq_mul]
      _ = dotProduct (Finset.sum l.support (fun i => l i • a i)) x := by
            symm
            simpa using
              (sum_dotProduct (s := l.support) (u := fun i => l i • a i) (v := x))
      _ = dotProduct (l.sum (fun i c => c • a i)) x := by
            rfl
  -- Rewrite the weighted sum using the prescribed coefficient identities.
  calc
    dotProduct a₀ x = dotProduct (l.sum (fun i c => c • a i)) x := by simpa [hsum]
    _ = Finset.sum l.support (fun i => l i * dotProduct (a i) x) := by rw [hdot]
    _ ≤ Finset.sum l.support (fun i => l i * α i) := hweighted
    _ = l.sum (fun i c => c * α i) := rfl
    _ ≤ α₀ := hscalar

/-- If the indexed feasible set has nonempty interior, its affine span has dimension `n`. -/
private lemma is_valid_inequality.finrank_system_of_nonemptyInterior
    {I : Type*} {n : ℕ} (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (hinterior : (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ α i}).Nonempty) :
    Module.finrank ℝ
        (affineSpan ℝ
          (intersectionOfHalfspaces (n := n) (Set.range fun i => (a i, α i)))).direction = n := by
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ α i}
  let Sstar : Set ((Fin n → ℝ) × ℝ) := Set.range fun i => (a i, α i)
  have hCeq : C = intersectionOfHalfspaces (n := n) Sstar := by
    -- Identify the pointwise feasible set with the range-indexed half-space intersection.
    ext x
    simpa [C, Sstar] using (mem_intersectionOfHalfspaces_range_iff a α x).symm
  have hconv : Convex ℝ C := by
    simpa [hCeq] using convex_intersectionOfHalfspaces (n := n) Sstar
  have hspan_top : affineSpan ℝ C = ⊤ :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top (s := C) hconv).1 (by simpa [C] using hinterior)
  have hspan_nonempty : (affineSpan ℝ C : Set (Fin n → ℝ)).Nonempty := by
    simpa [hspan_top] using (Set.univ_nonempty : (Set.univ : Set (Fin n → ℝ)).Nonempty)
  have hdir_top : (affineSpan ℝ C).direction = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty (s := affineSpan ℝ C) hspan_nonempty).2
      hspan_top
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by
    calc
      Module.finrank ℝ (Fin n → ℝ) = Fintype.card (Fin n) := by
        exact (Module.finrank_fintype_fun_eq_card (R := ℝ) (η := Fin n))
      _ = n := by simp
  -- Convert the top-direction statement into the required `finrank = n` statement.
  calc
    Module.finrank ℝ
        (affineSpan ℝ (intersectionOfHalfspaces (n := n) (Set.range fun i => (a i, α i)))).direction =
        Module.finrank ℝ (affineSpan ℝ C).direction := by rw [← hCeq]
    _ =
        Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) := by rw [hdir_top]
    _ = Module.finrank ℝ (Fin n → ℝ) := by simp
    _ = n := hfin

/-- If the indexed feasible set has nonempty interior and the coefficient range is
nonempty, closed, bounded, and excludes zero, any valid inequality with nonzero normal
is already valid on a subsystem selected by `Fin n`. The selected indices may repeat. -/
lemma is_valid_inequality.exists_fin_subsystem_of_zero_not_mem_range
    {I : Type*} {n : ℕ} {a₀ : Fin n → ℝ} {α₀ : ℝ}
    (ha₀ : a₀ ≠ 0)
    (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (hinterior : (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ α i}).Nonempty)
    (hclosed : IsClosed (Set.range fun i => (a i, α i)))
    (hbounded : Bornology.IsBounded (Set.range fun i => (a i, α i)))
    (hconsequence :
      ∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ α i) → dotProduct a₀ x ≤ α₀)
    (hSstar_ne : (Set.range fun i => (a i, α i)).Nonempty)
    (hSstar0 : (0 : (Fin n → ℝ) × ℝ) ∉ Set.range fun i => (a i, α i)) :
    ∃ idx : Fin n → I,
      ∀ x : Fin n → ℝ,
        (∀ k : Fin n, dotProduct (a (idx k)) x ≤ α (idx k)) → dotProduct a₀ x ≤ α₀ := by
  classical
  let Sstar : Set ((Fin n → ℝ) × ℝ) := Set.range fun i => (a i, α i)
  let r : HalfspaceRep n := ⟨a₀, α₀, ha₀⟩
  have hdim :
      Module.finrank ℝ
          (affineSpan ℝ (intersectionOfHalfspaces (n := n) Sstar)).direction = n :=
    is_valid_inequality.finrank_system_of_nonemptyInterior a α hinterior
  have hsup : r.set ⊇ intersectionOfHalfspaces (n := n) Sstar := by
    intro x hx
    -- Translate the consequence hypothesis into half-space containment.
    have hxsys : ∀ i, dotProduct (a i) x ≤ α i :=
      (mem_intersectionOfHalfspaces_range_iff a α x).1 (by simpa [Sstar] using hx)
    change x ⬝ᵥ a₀ ≤ α₀
    simpa [r, HalfspaceRep.set, dotProduct_comm] using hconsequence hxsys
  rcases
      (HalfspaceRep.contains_system_iff_exists_fin_subsystem
        (n := n) (Sstar := Sstar) hSstar_ne hclosed hbounded hSstar0 hdim r).1 hsup with
    ⟨p, hp, hsubset⟩
  choose idx hidx using hp
  refine ⟨idx, ?_⟩
  intro x hx
  have hxmem :
      x ∈ ⋂ i : Fin n, {y : Fin n → ℝ | y ⬝ᵥ (p i).1 ≤ (p i).2} := by
    -- The chosen subsystem inequalities put `x` in the finite half-space intersection.
    refine Set.mem_iInter.mpr ?_
    intro i
    have hpi : p i = (a (idx i), α (idx i)) := by
      simpa using (hidx i).symm
    simpa [hpi, dotProduct_comm] using hx i
  have hxhalf : x ∈ r.set := hsubset hxmem
  simpa [r, HalfspaceRep.set, dotProduct_comm] using hxhalf

/-- Nonnegative weights on finitely many selected rows give nonnegative finitely supported
weights on the original index type with the same weighted normal and right-hand side,
even when selected indices repeat. -/
lemma Finsupp.exists_nonneg_of_fin_row_weights
    {I : Type*} {m n : ℕ}
    (idx : Fin m → I) (lam : Fin m → ℝ)
    (hlam : ∀ k : Fin m, 0 ≤ lam k)
    (a : I → (Fin n → ℝ)) (α : I → ℝ) :
    ∃ l : I →₀ ℝ,
      (∀ i : I, 0 ≤ l i) ∧
        l.sum (fun i c => c • a i) = ∑ k : Fin m, lam k • a (idx k) ∧
          l.sum (fun i c => c * α i) = ∑ k : Fin m, lam k * α (idx k) := by
  classical
  let l : I →₀ ℝ := ∑ k : Fin m, Finsupp.single (idx k) (lam k)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    -- Each packaged coefficient is a finite sum of nonnegative single-index contributions.
    have hterm : ∀ k : Fin m, 0 ≤ (Finsupp.single (idx k) (lam k) : I →₀ ℝ) i := by
      intro k
      by_cases hk : idx k = i
      · simp [hk, hlam]
      · simp [hk]
    simpa [l, Finset.sum_apply] using Finset.sum_nonneg (fun k hk => hterm k)
  · let f : I → ℝ →ₗ[ℝ] (Fin n → ℝ) := fun i => LinearMap.id.smulRight (a i)
    -- View `Finsupp.sum` as a linear map so repeated indices collapse automatically.
    change Finsupp.lsum ℝ f (∑ k : Fin m, Finsupp.single (idx k) (lam k)) = _
    rw [map_sum]
    simp [f]
  · let f : I → ℝ →ₗ[ℝ] ℝ := fun i => LinearMap.id.smulRight (α i)
    -- The scalar right-hand sides package in exactly the same way.
    change Finsupp.lsum ℝ f (∑ k : Fin m, Finsupp.single (idx k) (lam k)) = _
    rw [map_sum]
    simp [f]

/-- For a consistent indexed system, a valid inequality with nonzero normal has its
coefficient pair in the closure of the cone generated by the row pairs and the vertical
unit vector. -/
lemma is_valid_inequality.mem_closure_coneK_of_indexed
    {I : Type*} {n : ℕ} (a₀ : Fin n → ℝ) (α₀ : ℝ)
    (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (ha₀ : a₀ ≠ 0)
    (hconsistent : ∃ x : Fin n → ℝ, ∀ i, dotProduct (a i) x ≤ α i)
    (hconsequence :
      ∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ α i) → dotProduct a₀ x ≤ α₀) :
    (a₀, α₀) ∈ closure (coneK (n := n) (Set.range fun i => (a i, α i))) := by
  let Sstar : Set ((Fin n → ℝ) × ℝ) := Set.range fun i => (a i, α i)
  let r : HalfspaceRep n := ⟨a₀, α₀, ha₀⟩
  have hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → ℝ)) := by
    rcases hconsistent with ⟨x, hx⟩
    have hxmem : x ∈ intersectionOfHalfspaces (n := n) Sstar := by
      simpa [Sstar] using (mem_intersectionOfHalfspaces_range_iff a α x).2 hx
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hxmem⟩
  have hsup : r.set ⊇ intersectionOfHalfspaces (n := n) Sstar := by
    intro x hx
    have hxsys : ∀ i, dotProduct (a i) x ≤ α i := by
      simpa [Sstar] using (mem_intersectionOfHalfspaces_range_iff a α x).1 hx
    change x ⬝ᵥ a₀ ≤ α₀
    simpa [r, HalfspaceRep.set, dotProduct_comm] using hconsequence hxsys
  -- Apply the support-function argument in its closure form.
  simpa [Sstar, r] using
    (halfspace_contains_intersectionOfHalfspaces_imp_mem_closure_coneK
      (n := n) (Sstar := Sstar) hC_ne r hsup)

/-- If the indexed system is consistent and the target pair belongs to the cone generated
by the row pairs and the vertical unit vector, finitely supported nonnegative row weights
reproduce its normal with a weighted right-hand side at most the target bound. -/
lemma is_valid_inequality.exists_nonneg_finsupp_of_mem_coneK
    {I : Type*} {n : ℕ} (a₀ : Fin n → ℝ) (α₀ : ℝ)
    (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (hconsistent : ∃ x : Fin n → ℝ, ∀ i, dotProduct (a i) x ≤ α i)
    (hmemK : (a₀, α₀) ∈ coneK (n := n) (Set.range fun i => (a i, α i))) :
    ∃ l : I →₀ ℝ,
      (∀ i, 0 ≤ l i) ∧
        l.sum (fun i c => c • a i) = a₀ ∧
          l.sum (fun i c => c * α i) ≤ α₀ := by
  classical
  let Sstar : Set ((Fin n → ℝ) × ℝ) := Set.range fun i => (a i, α i)
  have hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → ℝ)) := by
    rcases hconsistent with ⟨x, hx⟩
    have hxmem : x ∈ intersectionOfHalfspaces (n := n) Sstar := by
      simpa [Sstar] using (mem_intersectionOfHalfspaces_range_iff a α x).2 hx
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hxmem⟩
  rcases
      mem_coneK_imp_exists_conicCombination_le (n := n) (Sstar := Sstar) (xStar := a₀)
        (muStar := α₀) hC_ne (by simpa [Sstar] using hmemK) with
    ⟨m, hm, p, lam0, lam, hp, hlam0, hlam, hEq⟩
  choose idx hidx using hp
  have hcomponents :
      a₀ = ∑ k, lam k • (p k).1 ∧ α₀ ≥ ∑ k, lam k * (p k).2 :=
    conicCombination_components (n := n) (xStar := a₀) (muStar := α₀) (p := p)
      (lam0 := lam0) (lam := lam) hlam0 hEq
  rcases hcomponents with ⟨ha₀_sum, hα₀_sum⟩
  have hvec :
      a₀ = ∑ k : Fin m, lam k • a (idx k) := by
    calc
      a₀ = ∑ k : Fin m, lam k • (p k).1 := ha₀_sum
      _ = ∑ k : Fin m, lam k • a (idx k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_eq : p k = (a (idx k), α (idx k)) := by
              simpa using (hidx k).symm
            simpa [hk_eq]
  have hscalar :
      ∑ k : Fin m, lam k * α (idx k) ≤ α₀ := by
    calc
      ∑ k : Fin m, lam k * α (idx k) = ∑ k : Fin m, lam k * (p k).2 := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_eq : p k = (a (idx k), α (idx k)) := by
              simpa using (hidx k).symm
            simp [hk_eq]
      _ ≤ α₀ := hα₀_sum
  rcases
      Finsupp.exists_nonneg_of_fin_row_weights idx lam hlam a α with
    ⟨l, hl_nonneg, hl_vec, hl_scalar⟩
  refine ⟨l, hl_nonneg, ?_, ?_⟩
  · calc
      l.sum (fun i c => c • a i) = ∑ k : Fin m, lam k • a (idx k) := hl_vec
      _ = a₀ := hvec.symm
  · calc
      l.sum (fun i c => c * α i) = ∑ k : Fin m, lam k * α (idx k) := hl_scalar
      _ ≤ α₀ := hscalar

/-- A valid inequality with zero normal for a consistent system is certified by the zero
finitely supported multiplier. -/
private lemma is_valid_inequality.exists_zero_normal_finsupp
    {I : Type*} {n : ℕ} (α₀ : ℝ)
    (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (hconsistent : ∃ x : Fin n → ℝ, ∀ i, dotProduct (a i) x ≤ α i)
    (hconsequence :
      ∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ α i) → dotProduct (0 : Fin n → ℝ) x ≤ α₀) :
    ∃ l : I →₀ ℝ,
      (∀ i, 0 ≤ l i) ∧
        l.sum (fun i c => c • a i) = (0 : Fin n → ℝ) ∧
          l.sum (fun i c => c * α i) ≤ α₀ := by
  rcases hconsistent with ⟨x, hx⟩
  have hα₀ : 0 ≤ α₀ := by
    -- Evaluating the consequence at one feasible point forces the scalar bound.
    simpa using hconsequence hx
  refine ⟨0, ?_, ?_, ?_⟩
  · intro i
    simp
  · simp
  · simpa using hα₀

/-- For a consistent indexed system with nonempty feasible interior and a closed bounded
range of coefficient pairs excluding zero, a target inequality is valid exactly when a
finitely supported nonnegative combination of the rows reproduces its normal and has
weighted right-hand side at most its bound. -/
theorem is_valid_inequality.indexed_iff_exists_nonneg_finsupp
    {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (α₀ : ℝ)
    (a : I → (Fin n → ℝ)) (α : I → ℝ)
    (hconsistent : ∃ x : Fin n → ℝ, ∀ i, dotProduct (a i) x ≤ α i)
    (hinterior : (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ α i}).Nonempty)
    (hclosed : IsClosed (Set.range fun i => (a i, α i)))
    (hbounded : Bornology.IsBounded (Set.range fun i => (a i, α i)))
    (hzeroFree : (0 : (Fin n → ℝ) × ℝ) ∉ Set.range fun i => (a i, α i)) :
    (∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ α i) → dotProduct a₀ x ≤ α₀) ↔
      ∃ l : I →₀ ℝ,
        (∀ i, 0 ≤ l i) ∧
          l.sum (fun i c => c • a i) = a₀ ∧
          l.sum (fun i c => c * α i) ≤ α₀ := by
  constructor
  · intro hconsequence
    by_cases hzero : a₀ = 0
    · -- The zero-normal branch collapses to the scalar inequality `0 ≤ α₀`.
      have hzeroConsequence :
          ∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ α i) →
            dotProduct (0 : Fin n → ℝ) x ≤ α₀ := by
        simpa [hzero] using hconsequence
      simpa [hzero] using
        is_valid_inequality.exists_zero_normal_finsupp α₀ a α hconsistent hzeroConsequence
    · have ha₀ : a₀ ≠ 0 := hzero
      by_cases hSstar_ne : (Set.range fun i => (a i, α i)).Nonempty
      · rcases
          is_valid_inequality.exists_fin_subsystem_of_zero_not_mem_range
            ha₀ a α hinterior hclosed hbounded hconsequence hSstar_ne hzeroFree with
          ⟨idx, hidxConsequence⟩
        have hconsistent_fin :
            ∃ x : Fin n → ℝ, ∀ k : Fin n, dotProduct (a (idx k)) x ≤ α (idx k) := by
          rcases hconsistent with ⟨x, hx⟩
          exact ⟨x, fun k => hx (idx k)⟩
        have hfiniteCert :
            ∃ lam : Fin n → ℝ, 0 ≤ lam ∧
              (∑ k, lam k • a (idx k)) = a₀ ∧
                (∑ k, lam k * α (idx k)) ≤ α₀ := by
          exact
            (is_valid_inequality.iff_exists_nonneg_row_combination
              a₀ α₀ ((fun k => a (idx k)) : Matrix (Fin n) (Fin n) ℝ)
              (fun k => α (idx k)) hconsistent_fin).1
                (is_valid_inequality_iff.mpr hidxConsequence)
        rcases hfiniteCert with ⟨lam, hlam, hvec, hscalar⟩
        rcases
            Finsupp.exists_nonneg_of_fin_row_weights idx lam
              (fun k => hlam k) a α with
          ⟨l, hl_nonneg, hl_vec, hl_scalar⟩
        refine ⟨l, hl_nonneg, ?_, ?_⟩
        · simpa [hvec] using hl_vec
        · calc
            l.sum (fun i c => c * α i) = ∑ k : Fin n, lam k * α (idx k) := hl_scalar
            _ ≤ α₀ := hscalar
      · let x : Fin n → ℝ := ((α₀ + 1) / dotProduct a₀ a₀) • a₀
        have hself_ne : dotProduct a₀ a₀ ≠ 0 := by
          intro hself_zero
          exact ha₀ ((dotProduct_self_eq_zero (v := a₀)).1 hself_zero)
        have hfeasible : ∀ i, dotProduct (a i) x ≤ α i := by
          intro i
          exact (hSstar_ne ⟨(a i, α i), ⟨i, rfl⟩⟩).elim
        have hx_value : dotProduct a₀ x = α₀ + 1 := by
          -- With no system inequalities at all, the feasible set is all of `ℝⁿ`; use a point
          -- that violates the claimed consequence.
          calc
            dotProduct a₀ x = ((α₀ + 1) / dotProduct a₀ a₀) * dotProduct a₀ a₀ := by
              simp [x]
            _ = α₀ + 1 := by
              field_simp [hself_ne]
        have hbad : False := by
          have hx_le : dotProduct a₀ x ≤ α₀ := hconsequence hfeasible
          rw [hx_value] at hx_le
          linarith
        exact False.elim hbad
  · rintro ⟨l, hl_nonneg, hsum, hscalar⟩
    -- The reverse implication is the direct weighted-sum argument over the finite support.
    exact
      is_valid_inequality.of_nonneg_finsupp
        a₀ α₀ a α l hl_nonneg hsum hscalar

/-- The range of the row family lifted by a fixed zero coordinate is closed and
bounded exactly when the original range is closed and bounded. -/
lemma isClosed_bounded_range_zeroLift_iff
    {I : Type*} {n : ℕ} (a : I → (Fin n → ℝ)) :
    (IsClosed (Set.range fun i => (a i, (0 : ℝ))) ∧
      Bornology.IsBounded (Set.range fun i => (a i, (0 : ℝ)))) ↔
      IsClosed (Set.range a) ∧ Bornology.IsBounded (Set.range a) := by
  let lift : (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun x => (x, 0)
  have hlift_preimage :
      Set.range a = lift ⁻¹' Set.range (fun i => (a i, (0 : ℝ))) := by
    -- Reading off the zero-lifted range through `x ↦ (x, 0)` recovers the original range.
    ext x
    simp [lift]
  have hlift_prod :
      Set.range (fun i => (a i, (0 : ℝ))) = Set.range a ×ˢ ({0} : Set ℝ) := by
    -- The lifted range is exactly the product of the original range with the singleton `{0}`.
    ext y
    rcases y with ⟨x, r⟩
    constructor
    · rintro ⟨i, hi⟩
      cases hi
      exact ⟨⟨i, rfl⟩, by simp⟩
    · rintro ⟨hx, hr⟩
      rcases hx with ⟨i, hi⟩
      have hr0 : r = 0 := by simpa using hr
      refine ⟨i, ?_⟩
      simp [hi, hr0]
  have hlift_fst_image :
      Set.range a = Prod.fst '' Set.range (fun i => (a i, (0 : ℝ))) := by
    -- Projecting the lifted range to the first coordinate forgets only the fixed zero entry.
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(a i, (0 : ℝ)), ⟨i, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, hy⟩
      exact ⟨i, hy⟩
  constructor
  · rintro ⟨hclosed, hbounded⟩
    refine ⟨?_, ?_⟩
    · -- Pulling back the lifted closed set along `x ↦ (x, 0)` recovers closedness of `range a`.
      rw [hlift_preimage]
      exact IsClosed.preimage (continuous_id.prodMk continuous_const) hclosed
    · -- Boundedness descends along the first-coordinate projection.
      rw [hlift_fst_image]
      exact hbounded.image_fst
  · rintro ⟨hclosed, hbounded⟩
    refine ⟨?_, ?_⟩
    · -- Closedness ascends because the lifted range is a product with the closed singleton `{0}`.
      rw [hlift_prod]
      exact hclosed.prod isClosed_singleton
    · -- Boundedness ascends for the same product description.
      rw [hlift_prod]
      exact
        hbounded.prod
          (Bornology.isBounded_singleton : Bornology.IsBounded ({(0 : ℝ)} : Set ℝ))

/-- With nonempty feasible interior and a closed vertical cone, a valid
homogeneous inequality has a nonnegative certificate with at most `n` rows.
Closedness turns closure membership into actual cone membership, and
the conic representation gives the dimension bound. -/
private lemma is_valid_inequality.exists_homogeneous_certificate_of_closed_cone
    {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (a : I → (Fin n → ℝ))
    (_hinterior : (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ 0}).Nonempty)
    (hclosedLiftedCone :
      IsClosed (coneK (n := n) (Set.range fun i => (a i, (0 : ℝ)))))
    (hconsequence :
      ∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ 0) → dotProduct a₀ x ≤ 0) :
    ∃ m : ℕ, m ≤ n ∧
      ∃ indices : Fin m → I,
        ∃ coeffs : Fin m → ℝ,
          (∀ k, 0 ≤ coeffs k) ∧ a₀ = ∑ k, coeffs k • a (indices k) := by
  by_cases hzero : a₀ = 0
  · refine ⟨0, Nat.zero_le n, Fin.elim0, Fin.elim0, ?_, ?_⟩
    · intro k
      exact Fin.elim0 k
    · -- The zero target vector already has the empty conic certificate.
      simp [hzero]
  · let Sstar : Set ((Fin n → ℝ) × ℝ) := Set.range fun i => (a i, (0 : ℝ))
    have hzeroFeasible : ∃ x : Fin n → ℝ, ∀ i, dotProduct (a i) x ≤ 0 := by
      refine ⟨0, ?_⟩
      intro i
      -- The homogeneous system is always consistent at the origin.
      simp
    have hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → ℝ)) := by
      have hzeroMem : (0 : Fin n → ℝ) ∈ intersectionOfHalfspaces (n := n) Sstar := by
        -- The origin belongs to the half-space intersection of the lifted row set.
        simpa [Sstar] using
          (mem_intersectionOfHalfspaces_range_iff
            a (fun _ => (0 : ℝ)) (0 : Fin n → ℝ)).2 (fun i => by simp)
      exact Set.nonempty_iff_ne_empty.mp ⟨0, hzeroMem⟩
    have hmemClosure :
        (a₀, (0 : ℝ)) ∈ closure (coneK (n := n) Sstar) :=
      is_valid_inequality.mem_closure_coneK_of_indexed
        (a₀ := a₀) (α₀ := 0) (a := a) (α := fun _ => (0 : ℝ)) hzero hzeroFeasible
        hconsequence
    have hmemCone :
        (a₀, (0 : ℝ)) ∈ coneK (n := n) Sstar := by
      -- Closedness identifies the cone with its closure.
      change (a₀, (0 : ℝ)) ∈ coneK (Set.range fun i => (a i, (0 : ℝ)))
      change (a₀, (0 : ℝ)) ∈ closure (coneK (Set.range fun i => (a i, (0 : ℝ)))) at hmemClosure
      rwa [hclosedLiftedCone.closure_eq] at hmemClosure
    rcases
        mem_coneK_imp_exists_conicCombination_le (n := n) (Sstar := Sstar)
          (xStar := a₀) (muStar := (0 : ℝ)) hC_ne hmemCone with
      ⟨m, hm, p, lam0, coeffs, hp, hlam0, hcoeffs, hEq⟩
    choose indices hindices using hp
    have hcomponents :
        a₀ = ∑ k : Fin m, coeffs k • (p k).1 ∧
          (0 : ℝ) ≥ ∑ k : Fin m, coeffs k * (p k).2 :=
      conicCombination_components (n := n) (xStar := a₀) (muStar := (0 : ℝ))
        (p := p) (lam0 := lam0) (lam := coeffs) hlam0 hEq
    rcases hcomponents with ⟨hvec, _⟩
    have hsum :
        a₀ = ∑ k : Fin m, coeffs k • a (indices k) := by
      -- Forget the zero scalar coordinate and read only the vector component.
      calc
        a₀ = ∑ k : Fin m, coeffs k • (p k).1 := hvec
        _ = ∑ k : Fin m, coeffs k • a (indices k) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              have hk_eq : p k = (a (indices k), (0 : ℝ)) := by
                simpa using (hindices k).symm
              simp [hk_eq]
    -- The conic representation gives the dimension bound.
    exact ⟨m, hm, indices, coeffs, hcoeffs, hsum⟩

/-- For a homogeneous indexed system with nonempty feasible interior and a
closed vertical cone of zero-lifted rows, validity is equivalent to a
nonnegative combination of at most `n` rows. The reverse implication
follows by summing the weighted inequalities. -/
lemma is_valid_inequality.homogeneous_indexed_iff_of_closed_cone
    {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (a : I → (Fin n → ℝ))
    (hinterior : (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ 0}).Nonempty)
    (hclosedLiftedCone :
      IsClosed (coneK (n := n) (Set.range fun i => (a i, (0 : ℝ))))) :
    (∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ 0) → dotProduct a₀ x ≤ 0) ↔
      ∃ m : ℕ, m ≤ n ∧
        ∃ indices : Fin m → I,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧ a₀ = ∑ k, coeffs k • a (indices k) := by
  constructor
  · intro hconsequence
    exact is_valid_inequality.exists_homogeneous_certificate_of_closed_cone
      a₀ a hinterior hclosedLiftedCone hconsequence
  · rintro ⟨m, hm, indices, coeffs, hcoeffs, hsum⟩
    -- Collect repeated indices into finitely supported weights before summing the rows.
    rcases
        Finsupp.exists_nonneg_of_fin_row_weights
          (idx := indices) (lam := coeffs) hcoeffs a (fun _ => (0 : ℝ)) with
      ⟨l, hl_nonneg, hl_vec, _hl_scalar⟩
    have hvec :
        l.sum (fun i c => c • a i) = a₀ := by
      calc
        l.sum (fun i c => c • a i) = ∑ k : Fin m, coeffs k • a (indices k) := hl_vec
        _ = a₀ := hsum.symm
    have hconsequence :=
      is_valid_inequality.of_nonneg_finsupp
        (a₀ := a₀) (α₀ := (0 : ℝ)) (a := a) (α := fun _ => (0 : ℝ))
        l hl_nonneg hvec (by simp)
    -- The reverse implication is purely algebraic: any finite nonnegative conic
    -- combination of rows preserves validity on every feasible point.
    exact hconsequence

/-- Let `a` be an indexed family of normals in `ℝⁿ` with closed bounded range
excluding zero. If the homogeneous feasible set has nonempty interior,
`dotProduct a₀ x ≤ 0` holds on that set exactly when `a₀` is a nonnegative
combination of at most `n` rows. -/
theorem is_valid_inequality.homogeneous_indexed_iff_exists_fin_certificate
    {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (a : I → (Fin n → ℝ))
    (hinterior : (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ 0}).Nonempty)
    (hclosed : IsClosed (Set.range a))
    (hbounded : Bornology.IsBounded (Set.range a))
    (hzeroFree : (0 : Fin n → ℝ) ∉ Set.range a) :
    (∀ ⦃x : Fin n → ℝ⦄, (∀ i, dotProduct (a i) x ≤ 0) → dotProduct a₀ x ≤ 0) ↔
      ∃ m : ℕ, m ≤ n ∧
        ∃ indices : Fin m → I,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧ a₀ = ∑ k, coeffs k • a (indices k) := by
  constructor
  · intro hconsequence
    by_cases hzero : a₀ = 0
    · refine ⟨0, Nat.zero_le n, Fin.elim0, Fin.elim0, ?_, ?_⟩
      · intro k
        exact Fin.elim0 k
      · simp [hzero]
    · have ha₀ : a₀ ≠ 0 := hzero
      have hzeroLift :
          (0 : (Fin n → ℝ) × ℝ) ∉ Set.range fun i => (a i, (0 : ℝ)) := by
        intro hmem
        rcases hmem with ⟨i, hi⟩
        apply hzeroFree
        refine ⟨i, ?_⟩
        simpa using congrArg Prod.fst hi
      have hzeroLiftClosedBounded :
          IsClosed (Set.range fun i => (a i, (0 : ℝ))) ∧
            Bornology.IsBounded (Set.range fun i => (a i, (0 : ℝ))) :=
        (isClosed_bounded_range_zeroLift_iff (a := a)).2 ⟨hclosed, hbounded⟩
      by_cases hRange_ne : (Set.range a).Nonempty
      · have hzeroLift_ne : (Set.range fun i => (a i, (0 : ℝ))).Nonempty := by
          rcases hRange_ne with ⟨_, ⟨i, rfl⟩⟩
          exact ⟨(a i, (0 : ℝ)), ⟨i, rfl⟩⟩
        rcases
            is_valid_inequality.exists_fin_subsystem_of_zero_not_mem_range
              ha₀ a (fun _ => (0 : ℝ)) hinterior hzeroLiftClosedBounded.1
              hzeroLiftClosedBounded.2 hconsequence hzeroLift_ne hzeroLift with
          ⟨idx, hidxConsequence⟩
        have hfiniteCert :
            ∃ coeffs : Fin n → ℝ,
              0 ≤ coeffs ∧ (∑ k, coeffs k • a (idx k)) = a₀ := by
          exact
            (is_valid_inequality.iff_exists_nonneg_row_combination_zero
              a₀ ((fun k => a (idx k)) : Matrix (Fin n) (Fin n) ℝ)).1
                (is_valid_inequality_iff.mpr fun x hx => hidxConsequence x hx)
        rcases hfiniteCert with ⟨coeffs, hcoeffs, hsum⟩
        exact ⟨n, le_rfl, idx, coeffs, fun k => hcoeffs k, hsum.symm⟩
      · have hfeasible : ∀ i, dotProduct (a i) a₀ ≤ 0 := by
          intro i
          exact (hRange_ne ⟨a i, ⟨i, rfl⟩⟩).elim
        have hx_le : dotProduct a₀ a₀ ≤ 0 := hconsequence hfeasible
        have hself_nonneg : 0 ≤ dotProduct a₀ a₀ := by
          simpa [dotProduct] using
            (Finset.sum_nonneg fun i _ => mul_self_nonneg (a₀ i))
        have hself_ne : dotProduct a₀ a₀ ≠ 0 := by
          intro hself_zero
          exact ha₀ ((dotProduct_self_eq_zero (v := a₀)).1 hself_zero)
        have hself_pos : 0 < dotProduct a₀ a₀ :=
          lt_of_le_of_ne hself_nonneg (Ne.symm hself_ne)
        linarith
  · rintro ⟨m, hm, indices, coeffs, hcoeffs, hsum⟩ x hx
    calc
      dotProduct a₀ x = dotProduct (∑ k : Fin m, coeffs k • a (indices k)) x := by
        exact congrArg (fun v => dotProduct v x) hsum
      _ = ∑ k : Fin m, coeffs k * dotProduct (a (indices k)) x := by
            symm
            calc
              ∑ k : Fin m, coeffs k * dotProduct (a (indices k)) x
                  = ∑ k : Fin m, dotProduct (coeffs k • a (indices k)) x := by
                      refine Finset.sum_congr rfl ?_
                      intro k hk
                      simp [smul_eq_mul]
              _ = dotProduct (∑ k : Fin m, coeffs k • a (indices k)) x := by
                    simpa using
                      (sum_dotProduct
                        (s := (Finset.univ : Finset (Fin m)))
                        (u := fun k => coeffs k • a (indices k)) (v := x)).symm
      _ ≤ ∑ k : Fin m, coeffs k * 0 := by
            refine Finset.sum_le_sum ?_
            intro k hk
            exact mul_le_mul_of_nonneg_left (hx (indices k)) (hcoeffs k)
      _ = 0 := by simp
