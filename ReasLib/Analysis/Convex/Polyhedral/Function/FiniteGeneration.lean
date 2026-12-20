/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function
import Mathlib.Tactic

/-!
# Coefficient lemmas for finitely generated convex functions

The finite-generation representation uses nonnegative coefficients for point
and direction generators, with the point coefficients summing to one.
The lemmas relate those coefficients to epigraph height bounds. A nonnegative
coefficient on the vertical direction supplies the slack between the
generator objective and the epigraph height.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Topology

namespace PolyhedralConvexFunction

/-- the coefficient constraints appearing in the finitely generated
representation can be read as one bundled conjunction. -/
private lemma constraintBundle_wellTyped
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {x : Fin n → ℝ} {lam : Fin m → ℝ}
    (hlin : ∀ j, (∑ i, lam i * a i j) = x j)
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1)
    (hnonneg : ∀ i, 0 ≤ lam i) :
    (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i) := by
  exact ⟨hlin, hnorm, hnonneg⟩

/-- the linear objective naturally provides an `EReal` value via
coercion from `ℝ`. -/
private lemma objective_cast_toEReal
    {m : ℕ} {lam α : Fin m → ℝ} {r : EReal}
    (hr : r = ((∑ i, lam i * α i : ℝ) : EReal)) :
    ∃ q : ℝ, r = (q : EReal) := by
  refine ⟨∑ i, lam i * α i, ?_⟩
  simp [hr]

/-- any feasible coefficient family contributes its linear objective
value as an element of the representation infimum set. -/
private lemma objective_mem_representationSet
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    {x : Fin n → ℝ} {lam : Fin m → ℝ}
    (hlin : ∀ j, (∑ i, lam i * a i j) = x j)
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1)
    (hnonneg : ∀ i, 0 ≤ lam i) :
    (((∑ i, lam i * α i : ℝ) : EReal) ∈
      {r : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r = ((∑ i, lam i * α i : ℝ) : EReal)}) := by
  exact ⟨lam, hlin, hnorm, hnonneg, rfl⟩

/-- unpacking the definition immediately yields convexity on `univ`,
so this definition introduces no extra proof obligation beyond its fields. -/
private lemma noProofObligation
    {n : ℕ} {f : (Fin n → ℝ) → EReal} :
    IsFinitelyGeneratedConvexFunction n f →
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
  intro hf
  exact hf.1

/-- unpack the global finite-generation data from the definition. -/
lemma unpack_finitelyGeneratedData
    {n : ℕ} {f : (Fin n → ℝ) → EReal} :
    IsFinitelyGeneratedConvexFunction n f →
      ∃ (k m : ℕ) (a : Fin m → Fin n → ℝ) (α : Fin m → ℝ),
        k ≤ m ∧
          ∀ x,
            f x =
              sInf {r : EReal |
                ∃ (lam : Fin m → ℝ),
                  (∀ j, (∑ i, lam i * a i j) = x j) ∧
                  (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                    (fun i => lam i)) = 1 ∧
                  (∀ i, 0 ≤ lam i) ∧
                  r = ((∑ i, lam i * α i : ℝ) : EReal)} := by
  intro hf
  exact hf.2

/-- strict epigraph inequality at `(x, μ)` yields feasible
Text 19.0.10 coefficients whose objective value is strictly below `μ`. -/
lemma exists_feasibleCoeffs_lt_mu
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    (hfx_lt : f x < (μ : EReal)) :
    ∃ (lam : Fin m → ℝ),
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i) ∧
      ((∑ i, lam i * α i : ℝ) : EReal) < (μ : EReal) := by
  let Sx : Set EReal :=
    {r : EReal |
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        r = ((∑ i, lam i * α i : ℝ) : EReal)}
  have hsInf_lt : sInf Sx < (μ : EReal) := by
    simpa [Sx, hrepr x] using hfx_lt
  by_contra hNo
  have hmu_lower : (μ : EReal) ≤ sInf Sx := by
    refine le_sInf ?_
    intro r hrSx
    rcases hrSx with ⟨lam, hlin, hnorm, hnonneg, hrObj⟩
    have hr_not_lt : ¬ r < (μ : EReal) := by
      intro hrlt
      have hWitness :
          ∃ (lam : Fin m → ℝ),
            (∀ j, (∑ i, lam i * a i j) = x j) ∧
            (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
              (fun i => lam i)) = 1 ∧
            (∀ i, 0 ≤ lam i) ∧
            ((∑ i, lam i * α i : ℝ) : EReal) < (μ : EReal) := by
        refine ⟨lam, hlin, hnorm, hnonneg, ?_⟩
        simpa [hrObj] using hrlt
      exact hNo hWitness
    exact le_of_not_gt hr_not_lt
  exact (not_lt_of_ge hmu_lower hsInf_lt).elim

/-- any feasible Text 19.0.10 coefficients whose objective value
is bounded above by `μ` certify epigraph membership at `(x, μ)`. -/
private lemma mem_epigraph_univ_of_feasible_obj_le
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    {lam : Fin m → ℝ}
    (hlin : ∀ j, (∑ i, lam i * a i j) = x j)
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hobj_le : (∑ i, lam i * α i : ℝ) ≤ μ) :
    (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
  let Sx : Set EReal :=
    {r : EReal |
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        r = ((∑ i, lam i * α i : ℝ) : EReal)}
  have hsInf_le_obj : sInf Sx ≤ ((∑ i, lam i * α i : ℝ) : EReal) := by
    exact sInf_le ⟨lam, hlin, hnorm, hnonneg, rfl⟩
  have hfx_le_obj : f x ≤ ((∑ i, lam i * α i : ℝ) : EReal) := by
    simpa [Sx, hrepr x] using hsInf_le_obj
  have hobj_leE : ((∑ i, lam i * α i : ℝ) : EReal) ≤ (μ : EReal) := by
    exact_mod_cast hobj_le
  have hfx_le_mu : f x ≤ (μ : EReal) := le_trans hfx_le_obj hobj_leE
  exact (mem_epigraph_univ_iff (f := f)).2 hfx_le_mu

/-- any feasible Text 19.0.10 coefficients whose objective value
is strictly below `μ` certify epigraph membership at `(x, μ)`. -/
private lemma mem_epigraph_univ_of_feasible_obj_lt
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    {lam : Fin m → ℝ}
    (hlin : ∀ j, (∑ i, lam i * a i j) = x j)
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hobj_lt : ((∑ i, lam i * α i : ℝ) : EReal) < (μ : EReal)) :
    (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
  have hobj_leE : ((∑ i, lam i * α i : ℝ) : EReal) ≤ (μ : EReal) := le_of_lt hobj_lt
  have hobj_le : (∑ i, lam i * α i : ℝ) ≤ μ := by
    exact_mod_cast hobj_leE
  exact
    mem_epigraph_univ_of_feasible_obj_le
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) (lam := lam)
      hlin hnorm hnonneg hobj_le

/-- membership of `(x, μ)` in the transformed epigraph image is
equivalent to ordinary epigraph membership at `(x, μ)` via the append-coordinate linear equivalence. -/
private lemma mem_transformedEpigraphImage_iff_mem_epigraph_univ
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ} :
    (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
      ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) ↔
      (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
  constructor
  · intro hmem
    rcases hmem with ⟨p, hpEpi, hpImage⟩
    have hp : p = (x, μ) :=
      (prodLinearEquiv_append_coord (n := n)).injective hpImage
    simpa [hp] using hpEpi
  · intro hmem
    exact ⟨(x, μ), hmem, rfl⟩

/-- transformed-epigraph image membership directly yields
ordinary epigraph membership at `(x, μ)`. -/
private lemma mem_epigraph_univ_of_mem_transformedEpigraphImage
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ}
    (hmem :
      (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
        ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f)) :
    (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
  exact
    (mem_transformedEpigraphImage_iff_mem_epigraph_univ
      (n := n) (f := f) (x := x) (μ := μ)).1 hmem

/-- transformed-epigraph image membership implies the defining
epigraph inequality `f x ≤ μ` after coercion to `EReal`. -/
private lemma fx_leEReal_of_mem_transformedEpigraphImage
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ}
    (hmem :
      (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
        ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f)) :
    f x ≤ (μ : EReal) := by
  have hmemEpi : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f :=
    mem_epigraph_univ_of_mem_transformedEpigraphImage
      (n := n) (f := f) (x := x) (μ := μ) hmem
  exact (mem_epigraph_univ_iff (f := f)).1 hmemEpi

/-- packing coefficient-representation data into finite
generation of the transformed epigraph. -/
lemma mem_transformedEpigraphImage_of_decodedFeasible
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    (hdecode :
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        ((∑ i, lam i * α i : ℝ) : EReal) ≤ (μ : EReal)) :
    (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
      ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  rcases hdecode with ⟨lam, hlin, hnorm, hnonneg, hobj_le⟩
  have hobj_le_real : (∑ i, lam i * α i : ℝ) ≤ μ := by
    exact_mod_cast hobj_le
  have hqepi : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f :=
    mem_epigraph_univ_of_feasible_obj_le
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) (lam := lam)
      hlin hnorm hnonneg hobj_le_real
  exact
    (mem_transformedEpigraphImage_iff_mem_epigraph_univ
      (n := n) (f := f) (x := x) (μ := μ)).2 hqepi

/-- non-strict direct feasible objective data yields
membership in the transformed epigraph image. -/
private lemma mem_transformedEpigraphImage_of_directFeasible_le
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    {lam : Fin m → ℝ}
    (hlin : ∀ j, (∑ i, lam i * a i j) = x j)
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hobj_le : ((∑ i, lam i * α i : ℝ) : EReal) ≤ (μ : EReal)) :
    (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
      ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  have hdecode :
      ∃ (lam' : Fin m → ℝ),
        (∀ j, (∑ i, lam' i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam' i)) = 1 ∧
        (∀ i, 0 ≤ lam' i) ∧
        ((∑ i, lam' i * α i : ℝ) : EReal) ≤ (μ : EReal) := by
    exact ⟨lam, hlin, hnorm, hnonneg, hobj_le⟩
  exact
    mem_transformedEpigraphImage_of_decodedFeasible
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) hdecode

/-- strict objective feasibility data directly yields
membership in the transformed epigraph image. -/
private lemma mem_transformedEpigraphImage_of_directFeasible_lt
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    {lam : Fin m → ℝ}
    (hlin : ∀ j, (∑ i, lam i * a i j) = x j)
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1)
    (hnonneg : ∀ i, 0 ≤ lam i)
    (hobj_lt : ((∑ i, lam i * α i : ℝ) : EReal) < (μ : EReal)) :
    (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
      ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  have hqepi : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f :=
    mem_epigraph_univ_of_feasible_obj_lt
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) (lam := lam)
      hlin hnorm hnonneg hobj_lt
  exact
    (mem_transformedEpigraphImage_iff_mem_epigraph_univ
      (n := n) (f := f) (x := x) (μ := μ)).2 hqepi

/-- strict epigraph inequality gives feasible coefficients
with a non-strict objective upper bound. -/
private lemma exists_feasibleCoeffs_le_mu_of_strictIneq
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    (hfx_lt : f x < (μ : EReal)) :
    ∃ (lam : Fin m → ℝ),
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i) ∧
      ((∑ i, lam i * α i : ℝ) : EReal) ≤ (μ : EReal) := by
  rcases
      exists_feasibleCoeffs_lt_mu
        (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
        hrepr (x := x) (μ := μ) hfx_lt with
    ⟨lam, hlin, hnorm, hnonneg, hobj_lt⟩
  exact ⟨lam, hlin, hnorm, hnonneg, le_of_lt hobj_lt⟩

/-- strict epigraph inequality yields transformed-epigraph
membership by extracting feasible coefficients and weakening `<` to `≤`. -/
private lemma mem_transformedEpigraphImage_of_strictIneq
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ}
    (hrepr :
      ∀ x,
        f x =
          sInf {r : EReal |
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              r = ((∑ i, lam i * α i : ℝ) : EReal)})
    {x : Fin n → ℝ} {μ : ℝ}
    (hfx_lt : f x < (μ : EReal)) :
    (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
      ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  have hdecode :
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        ((∑ i, lam i * α i : ℝ) : EReal) ≤ (μ : EReal) :=
    exists_feasibleCoeffs_le_mu_of_strictIneq
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) hfx_lt
  exact
    mem_transformedEpigraphImage_of_decodedFeasible
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) hdecode

/-- unpacking finite-generation data and applying the strict
inequality decode step yields transformed-epigraph membership. -/
private lemma mem_transformedEpigraphImage_of_finitelyGenerated_strictIneq
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hfg : IsFinitelyGeneratedConvexFunction n f)
    {x : Fin n → ℝ} {μ : ℝ}
    (hfx_lt : f x < (μ : EReal)) :
    (prodLinearEquiv_append_coord (n := n)) (x, μ) ∈
      ((fun p => (prodLinearEquiv_append_coord (n := n)) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  rcases
      unpack_finitelyGeneratedData
        (n := n) (f := f) hfg with
    ⟨k, m, a, α, hk, hrepr⟩
  exact
    mem_transformedEpigraphImage_of_strictIneq
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr (x := x) (μ := μ) hfx_lt

/-- dropping a nonnegative vertical term from an objective
decomposition preserves an upper bound, both in `ℝ` and after coercion to `EReal`. -/
lemma objective_dropVertical_le
    {qCore tVert μ : ℝ}
    (hdecomp : qCore + tVert ≤ μ)
    (htVert_nonneg : 0 ≤ tVert) :
    qCore ≤ μ ∧ ((qCore : EReal) ≤ (μ : EReal)) := by
  have hreal : qCore ≤ μ := by linarith
  refine ⟨hreal, ?_⟩
  exact_mod_cast hreal

/-- summing over indices `< k` in `Fin (k + m)` is the same
as summing over `Fin k` via `Fin.castAdd`. -/
lemma sum_filter_lt_eq_sum_castAdd
    {k m : ℕ} (g : Fin (k + m) → ℝ) :
    Finset.sum (Finset.univ.filter (fun i : Fin (k + m) => (i : ℕ) < k)) (fun i => g i) =
      ∑ i : Fin k, g (Fin.castAdd m i) := by
  let h : Fin (k + m) → ℝ := fun i => if (i : ℕ) < k then g i else 0
  have hfilter :
      Finset.sum (Finset.univ.filter (fun i : Fin (k + m) => (i : ℕ) < k)) (fun i => g i) =
        ∑ i : Fin (k + m), h i := by
    simp [h, Finset.sum_filter]
  have hsplit :
      (∑ i : Fin (k + m), h i) =
        (∑ i : Fin k, h (Fin.castAdd m i)) + (∑ j : Fin m, h (Fin.natAdd k j)) := by
    simpa using (Fin.sum_univ_add (f := h))
  have hright_zero : (∑ j : Fin m, h (Fin.natAdd k j)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hnot : ¬ ((Fin.natAdd k j : Fin (k + m)) : ℕ) < k := by
      exact Nat.not_lt.mpr (Nat.le_add_right k (j : ℕ))
    simp [h]
  have hleft : (∑ i : Fin k, h (Fin.castAdd m i)) = ∑ i : Fin k, g (Fin.castAdd m i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [h]
  calc
    Finset.sum (Finset.univ.filter (fun i : Fin (k + m) => (i : ℕ) < k)) (fun i => g i)
        = ∑ i : Fin (k + m), h i := hfilter
    _ = (∑ i : Fin k, h (Fin.castAdd m i)) + (∑ j : Fin m, h (Fin.natAdd k j)) := hsplit
    _ = (∑ i : Fin k, h (Fin.castAdd m i)) := by rw [hright_zero, add_zero]
    _ = ∑ i : Fin k, g (Fin.castAdd m i) := hleft

/-- transport the `< k` filtered sum on `Fin m`
to the left block of `Fin (k + (m - k))` via the canonical cast induced by `k ≤ m`. -/
private lemma sum_filter_lt_eq_sum_leftBlock_cast
    {k m : ℕ} (hk : k ≤ m) (lam : Fin m → ℝ) :
    (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)) (fun i => lam i)) =
      ∑ i : Fin k, lam ((Fin.cast (Nat.add_sub_of_le hk)) (Fin.castAdd (m - k) i)) := by
  let hkm : k + (m - k) = m := Nat.add_sub_of_le hk
  let castKM : Fin (k + (m - k)) → Fin m := Fin.cast hkm
  have hleft_from_cast :
      (∑ i : Fin k, lam (castKM (Fin.castAdd (m - k) i))) =
        (Finset.sum (Finset.univ.filter (fun i : Fin (k + (m - k)) => (i : ℕ) < k))
          (fun i => lam (castKM i))) := by
    rw [sum_filter_lt_eq_sum_castAdd
      (k := k) (m := m - k) (g := fun i => lam (castKM i))]
  let e : Fin (k + (m - k)) ≃ Fin m := finCongr hkm
  have htransport :
      (∑ i : Fin (k + (m - k)), if ((e i : Fin m) : ℕ) < k then lam (e i) else 0) =
        (∑ j : Fin m, if (j : ℕ) < k then lam j else 0) := by
    simpa [e] using
      (Equiv.sum_comp e (fun j : Fin m => if (j : ℕ) < k then lam j else 0))
  have htransport' :
      (∑ i : Fin (k + (m - k)), if (i : ℕ) < k then lam (castKM i) else 0) =
        (∑ i : Fin (k + (m - k)), if ((e i : Fin m) : ℕ) < k then lam (e i) else 0) := by
    simp [e, castKM]
  have hfilter_cast :
      (Finset.sum (Finset.univ.filter (fun i : Fin (k + (m - k)) => (i : ℕ) < k))
        (fun i => lam (castKM i))) =
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) := by
    calc
      (Finset.sum (Finset.univ.filter (fun i : Fin (k + (m - k)) => (i : ℕ) < k))
        (fun i => lam (castKM i)))
          = (∑ i : Fin (k + (m - k)), if (i : ℕ) < k then lam (castKM i) else 0) := by
              simp [Finset.sum_filter]
      _ = (∑ i : Fin (k + (m - k)), if ((e i : Fin m) : ℕ) < k then lam (e i) else 0) :=
            htransport'
      _ = (∑ j : Fin m, if (j : ℕ) < k then lam j else 0) := htransport
      _ =
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) := by
              simp [Finset.sum_filter]
  exact (hleft_from_cast.trans hfilter_cast).symm

/-- summing over indices not `< k` in `Fin (k + m)` is the same
as summing over the right block via `Fin.natAdd`. -/
private lemma sum_filter_not_lt_eq_sum_natAdd
    {k m : ℕ} (g : Fin (k + m) → ℝ) :
    Finset.sum (Finset.univ.filter (fun i : Fin (k + m) => ¬ ((i : ℕ) < k))) (fun i => g i) =
      ∑ j : Fin m, g (Fin.natAdd k j) := by
  let h : Fin (k + m) → ℝ := fun i => if ¬ ((i : ℕ) < k) then g i else 0
  have hfilter :
      Finset.sum (Finset.univ.filter (fun i : Fin (k + m) => ¬ ((i : ℕ) < k))) (fun i => g i) =
        ∑ i : Fin (k + m), h i := by
    simp [h, Finset.sum_filter]
  have hsplit :
      (∑ i : Fin (k + m), h i) =
        (∑ i : Fin k, h (Fin.castAdd m i)) + (∑ j : Fin m, h (Fin.natAdd k j)) := by
    simpa using (Fin.sum_univ_add (f := h))
  have hleft_zero : (∑ i : Fin k, h (Fin.castAdd m i)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [h]
  have hright : (∑ j : Fin m, h (Fin.natAdd k j)) = ∑ j : Fin m, g (Fin.natAdd k j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hnot : ¬ ((Fin.natAdd k j : Fin (k + m)) : ℕ) < k := by
      exact Nat.not_lt.mpr (Nat.le_add_right k (j : ℕ))
    simp [h]
  calc
    Finset.sum (Finset.univ.filter (fun i : Fin (k + m) => ¬ ((i : ℕ) < k))) (fun i => g i)
        = ∑ i : Fin (k + m), h i := hfilter
    _ = (∑ i : Fin k, h (Fin.castAdd m i)) + (∑ j : Fin m, h (Fin.natAdd k j)) := hsplit
    _ = (∑ j : Fin m, h (Fin.natAdd k j)) := by rw [hleft_zero, zero_add]
    _ = ∑ j : Fin m, g (Fin.natAdd k j) := hright

/-- transport the `¬(< k)` filtered sum on `Fin m` to the right
block of `Fin (k + (m - k))` via the canonical cast induced by `k ≤ m`. -/
private lemma sum_filter_not_lt_eq_sum_rightBlock_cast
    {k m : ℕ} (hk : k ≤ m) (lam : Fin m → ℝ) :
    (Finset.sum (Finset.univ.filter (fun i : Fin m => ¬ ((i : ℕ) < k))) (fun i => lam i)) =
      ∑ j : Fin (m - k), lam ((Fin.cast (Nat.add_sub_of_le hk)) (Fin.natAdd k j)) := by
  let hkm : k + (m - k) = m := Nat.add_sub_of_le hk
  let castKM : Fin (k + (m - k)) → Fin m := Fin.cast hkm
  have hright_from_cast :
      (Finset.sum (Finset.univ.filter (fun i : Fin (k + (m - k)) => ¬ ((i : ℕ) < k))
        ) (fun i => lam (castKM i))) =
        (∑ j : Fin (m - k), lam (castKM (Fin.natAdd k j))) := by
    simpa using
      (sum_filter_not_lt_eq_sum_natAdd
        (k := k) (m := m - k) (g := fun i => lam (castKM i)))
  let e : Fin (k + (m - k)) ≃ Fin m := finCongr hkm
  have htransport :
      (∑ i : Fin (k + (m - k)), if ¬ (((e i : Fin m) : ℕ) < k) then lam (e i) else 0) =
        (∑ j : Fin m, if ¬ ((j : ℕ) < k) then lam j else 0) := by
    simpa [e] using
      (Equiv.sum_comp e (fun j : Fin m => if ¬ ((j : ℕ) < k) then lam j else 0))
  have htransport' :
      (∑ i : Fin (k + (m - k)), if ¬ ((i : ℕ) < k) then lam (castKM i) else 0) =
        (∑ i : Fin (k + (m - k)), if ¬ (((e i : Fin m) : ℕ) < k) then lam (e i) else 0) := by
    simp [e, castKM]
  have hfilter_cast :
      (Finset.sum (Finset.univ.filter (fun i : Fin (k + (m - k)) => ¬ ((i : ℕ) < k))
        ) (fun i => lam (castKM i))) =
        (Finset.sum (Finset.univ.filter (fun i : Fin m => ¬ ((i : ℕ) < k)))
          (fun i => lam i)) := by
    calc
      (Finset.sum (Finset.univ.filter (fun i : Fin (k + (m - k)) => ¬ ((i : ℕ) < k))
        ) (fun i => lam (castKM i)))
          = (∑ i : Fin (k + (m - k)), if ¬ ((i : ℕ) < k) then lam (castKM i) else 0) := by
              simp [Finset.sum_filter]
      _ = (∑ i : Fin (k + (m - k)), if ¬ (((e i : Fin m) : ℕ) < k) then lam (e i) else 0) :=
            htransport'
      _ = (∑ j : Fin m, if ¬ ((j : ℕ) < k) then lam j else 0) := htransport
      _ =
          (Finset.sum (Finset.univ.filter (fun i : Fin m => ¬ ((i : ℕ) < k)))
            (fun i => lam i)) := by
              simp [Finset.sum_filter]
  exact hfilter_cast.symm.trans hright_from_cast

/-- transport both filtered coefficient sums from `Fin m`
to the left and right packed blocks in one statement via the canonical cast from `k ≤ m`. -/
private lemma sum_filter_split_eq_pair_leftRight_cast
    {k m : ℕ} (hk : k ≤ m) (lam : Fin m → ℝ) :
    ((Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)) (fun i => lam i)) =
      ∑ i : Fin k, lam ((Fin.cast (Nat.add_sub_of_le hk)) (Fin.castAdd (m - k) i))) ∧
      ((Finset.sum (Finset.univ.filter (fun i : Fin m => ¬ ((i : ℕ) < k)))
        (fun i => lam i)) =
        ∑ j : Fin (m - k), lam ((Fin.cast (Nat.add_sub_of_le hk)) (Fin.natAdd k j))) := by
  refine ⟨?_, ?_⟩
  · exact
      sum_filter_lt_eq_sum_leftBlock_cast
        (k := k) (m := m) hk lam
  · exact
      sum_filter_not_lt_eq_sum_rightBlock_cast
        (k := k) (m := m) hk lam

/-- the Text 19.0.10 normalization constraint transports to the
left packed block via the canonical cast induced by `k ≤ m`. -/
private lemma transport_normalization_to_leftBlock
    {k m : ℕ} (hk : k ≤ m) {lam : Fin m → ℝ}
    (hnorm :
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1) :
    (∑ i : Fin k, lam ((Fin.cast (Nat.add_sub_of_le hk)) (Fin.castAdd (m - k) i))) = 1 := by
  rw [← sum_filter_lt_eq_sum_leftBlock_cast
    (k := k) (m := m) hk lam]
  exact hnorm

/-- decoding second coordinates after packing by `Fin.append`
and `prodLinearEquiv_append_coord` recovers the appended second-coordinate family. -/
lemma decodeSymmSecondCoord_of_appendPacked
    {n r : ℕ}
    (uLeft : Fin 1 → (Fin n → ℝ) × ℝ)
    (uRight : Fin r → (Fin n → ℝ) × ℝ) :
    (fun j : Fin (1 + r) =>
      ((prodLinearEquiv_append_coord (n := n)).symm
        (Fin.append
          (fun i : Fin 1 => (prodLinearEquiv_append_coord (n := n)) (uLeft i))
          (fun i : Fin r => (prodLinearEquiv_append_coord (n := n)) (uRight i))
          j)).2) =
      Fin.append (fun i : Fin 1 => (uLeft i).2) (fun i : Fin r => (uRight i).2) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp
  · intro i
    simp

/-- split a packed-index sum into the left block,
the vertical singleton slot, and the right block. -/
private lemma splitPackedIndexSums_atVertical
    {k m : ℕ} (g : Fin (k + (1 + (m - k))) → ℝ) :
    (∑ i, g i) =
      (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
        g (Fin.natAdd k (Fin.castAdd (m - k) (0 : Fin 1))) +
          (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j))) := by
  have hsplitOuter :
      (∑ i, g i) =
        (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
          (∑ u : Fin (1 + (m - k)), g (Fin.natAdd k u)) := by
    simpa using (Fin.sum_univ_add (f := g))
  have hsplitInner :
      (∑ u : Fin (1 + (m - k)), g (Fin.natAdd k u)) =
        (∑ u : Fin 1, g (Fin.natAdd k (Fin.castAdd (m - k) u))) +
          (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j))) := by
    simpa using
      (Fin.sum_univ_add (f := fun u : Fin (1 + (m - k)) => g (Fin.natAdd k u)))
  have hone :
      (∑ u : Fin 1, g (Fin.natAdd k (Fin.castAdd (m - k) u))) =
        g (Fin.natAdd k (Fin.castAdd (m - k) (0 : Fin 1))) := by
    simp
  calc
    (∑ i, g i)
        =
          (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
            ((∑ u : Fin 1, g (Fin.natAdd k (Fin.castAdd (m - k) u))) +
              (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j)))) := by
            rw [hsplitOuter, hsplitInner]
    _ =
          (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
            (g (Fin.natAdd k (Fin.castAdd (m - k) (0 : Fin 1))) +
              (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j)))) := by
            rw [hone]
    _ =
          (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
            g (Fin.natAdd k (Fin.castAdd (m - k) (0 : Fin 1))) +
              (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j))) := by
            simpa [add_assoc]

/-- decoding a packed three-block linear sum (left points,
vertical singleton, right directions) recovers the original first-coordinate linear sum,
since the vertical block contributes `0`. -/
private lemma packedLinearSum_eq_originalLinearSum
    {n k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (uLeft : Fin k → Fin n → ℝ)
    (uRight : Fin (m - k) → Fin n → ℝ)
    (j0 : Fin n) :
    (∑ i : Fin (k + (1 + (m - k))),
      (Fin.append aFix bFix i) *
        (Fin.append uLeft (Fin.append (fun _ : Fin 1 => (0 : Fin n → ℝ)) uRight) i) j0) =
      (∑ i : Fin k, aFix i * uLeft i j0) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * uRight j j0) := by
  let g : Fin (k + (1 + (m - k))) → ℝ :=
    fun i =>
      (Fin.append aFix bFix i) *
        (Fin.append uLeft (Fin.append (fun _ : Fin 1 => (0 : Fin n → ℝ)) uRight) i) j0
  have hsplit :=
    splitPackedIndexSums_atVertical (k := k) (m := m) g
  calc
    (∑ i : Fin (k + (1 + (m - k))),
      (Fin.append aFix bFix i) *
        (Fin.append uLeft (Fin.append (fun _ : Fin 1 => (0 : Fin n → ℝ)) uRight) i) j0)
        = (∑ i, g i) := by rfl
    _ =
          (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
            g (Fin.natAdd k (Fin.castAdd (m - k) (0 : Fin 1))) +
              (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j))) := hsplit
    _ =
          (∑ i : Fin k, aFix i * uLeft i j0) +
            (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * uRight j j0) := by
          simp [g]

/-- decoding a packed three-block objective sum yields the
original objective plus the vertical coefficient contribution. -/
lemma packedObjectiveSum_eq_originalPlusVertical
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ) :
    (∑ i : Fin (k + (1 + (m - k))),
      (Fin.append aFix bFix i) *
        (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) =
      (∑ i : Fin k, aFix i * αLeft i) +
        bFix (Fin.castAdd (m - k) (0 : Fin 1)) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) := by
  let g : Fin (k + (1 + (m - k))) → ℝ :=
    fun i =>
      (Fin.append aFix bFix i) *
        (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)
  have hsplit :=
    splitPackedIndexSums_atVertical (k := k) (m := m) g
  calc
    (∑ i : Fin (k + (1 + (m - k))),
      (Fin.append aFix bFix i) *
        (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i))
        = (∑ i, g i) := by rfl
    _ =
          (∑ i : Fin k, g (Fin.castAdd (1 + (m - k)) i)) +
            g (Fin.natAdd k (Fin.castAdd (m - k) (0 : Fin 1))) +
              (∑ j : Fin (m - k), g (Fin.natAdd k (Fin.natAdd 1 j))) := hsplit
    _ =
          (∑ i : Fin k, aFix i * αLeft i) +
            bFix (Fin.castAdd (m - k) (0 : Fin 1)) +
            (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) := by
          simp [g, add_assoc]

/-- a packed-objective equality is equivalent to equality of the
decoded left-plus-vertical-plus-right objective decomposition. -/
private lemma packedObjective_eq_iff_originalPlusVertical_eq
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ} :
    ((∑ i : Fin (k + (1 + (m - k))),
      (Fin.append aFix bFix i) *
        (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ) ↔
      ((∑ i : Fin k, aFix i * αLeft i) +
        bFix (Fin.castAdd (m - k) (0 : Fin 1)) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) = μ) := by
  constructor <;> intro hEq
  ·
    simpa [packedObjectiveSum_eq_originalPlusVertical
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)] using hEq
  ·
    simpa [packedObjectiveSum_eq_originalPlusVertical
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)] using hEq

/-- a packed-objective upper bound and nonnegativity of the
vertical singleton coefficient imply the corresponding upper bound for the original objective,
both in `ℝ` and after coercion to `EReal`. -/
private lemma originalObjective_le_of_packedObjective_le
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_le :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) ≤ μ)
    (hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1))) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) ∧
      (((((∑ i : Fin k, aFix i * αLeft i) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤ (μ : EReal)) := by
  let qLeft : ℝ := ∑ i : Fin k, aFix i * αLeft i
  let qRight : ℝ := ∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j
  let tVert : ℝ := bFix (Fin.castAdd (m - k) (0 : Fin 1))
  let qCore : ℝ := qLeft + qRight
  have hdecomp_raw :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) =
        qLeft + tVert + qRight := by
    simpa [qLeft, tVert, qRight] using
      packedObjectiveSum_eq_originalPlusVertical
        (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
  have hpacked_as : qLeft + tVert + qRight ≤ μ := by
    simpa [hdecomp_raw] using hpacked_le
  have hqCore_plus_tVert : qCore + tVert ≤ μ := by
    calc
      qCore + tVert = qLeft + tVert + qRight := by
        calc
          qCore + tVert = (qLeft + qRight) + tVert := by rfl
          _ = qLeft + (qRight + tVert) := by rw [add_assoc]
          _ = qLeft + (tVert + qRight) := by rw [add_comm qRight tVert]
          _ = qLeft + tVert + qRight := by rw [← add_assoc]
      _ ≤ μ := hpacked_as
  have htVert_nonneg : 0 ≤ tVert := by
    simpa [tVert] using hvertical_nonneg
  have hdrop : qCore ≤ μ ∧ ((qCore : EReal) ≤ (μ : EReal)) :=
    objective_dropVertical_le
      (qCore := qCore) (tVert := tVert) (μ := μ)
      hqCore_plus_tVert htVert_nonneg
  simpa [qCore, qLeft, qRight] using hdrop

/-- if the packed objective equals `μ` and the vertical singleton
coefficient is nonnegative, then the decoded original objective is at most `μ` both in `ℝ` and,
after coercion, in `EReal`. -/
private lemma originalObjective_le_pair_of_packedObjective_eq
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1))) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) ∧
      (((((∑ i : Fin k, aFix i * αLeft i) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤
          (μ : EReal)) := by
  have hpacked_le :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) ≤ μ := by
    simpa [hpacked_eq]
  exact
    originalObjective_le_of_packedObjective_le
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_le hvertical_nonneg

/-- nonnegativity of all packed right-block coefficients yields
both nonnegativity of the distinguished vertical singleton and nonnegativity of every shifted
right-block coefficient. -/
private lemma verticalAndRightBlock_nonneg_of_allPackedNonneg
    {k m : ℕ}
    (bFix : Fin (1 + (m - k)) → ℝ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1)) ∧
      (∀ j : Fin (m - k), 0 ≤ bFix (Fin.natAdd 1 j)) := by
  refine ⟨?_, ?_⟩
  · exact hpacked_nonneg (Fin.castAdd (m - k) (0 : Fin 1))
  · intro j
    exact hpacked_nonneg (Fin.natAdd 1 j)

/-- if all packed right-block coefficients are nonnegative,
then the distinguished vertical singleton coefficient is nonnegative. -/
private lemma verticalSingleton_nonneg_of_allPackedNonneg
    {k m : ℕ}
    (bFix : Fin (1 + (m - k)) → ℝ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1)) := by
  exact
    (verticalAndRightBlock_nonneg_of_allPackedNonneg
      (k := k) (m := m) (bFix := bFix) hpacked_nonneg).1

/-- a packed objective equality together with nonnegativity of
all packed right-block coefficients yields the decoded original-objective bounds in `ℝ` and
`EReal`. -/
private lemma originalObjective_le_pair_of_packedObjective_eq_of_allPackedNonneg
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) ∧
      (((((∑ i : Fin k, aFix i * αLeft i) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤
          (μ : EReal)) := by
  have hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1)) :=
    verticalSingleton_nonneg_of_allPackedNonneg
      (bFix := bFix) hpacked_nonneg
  exact
    originalObjective_le_pair_of_packedObjective_eq
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hvertical_nonneg

/-- if the packed objective equals `μ` and all packed
right-block coefficients are nonnegative, then the decoded original objective is at most `μ`
in `ℝ`. -/
private lemma originalObjective_le_of_packedObjective_eq_of_allPackedNonneg
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) := by
  exact
    (originalObjective_le_pair_of_packedObjective_eq_of_allPackedNonneg
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hpacked_nonneg).1

/-- if the packed objective equals `μ` and all packed right-block
coefficients are nonnegative, then the decoded original objective is at most `μ` after coercion
to `EReal`. -/
private lemma originalObjective_leEReal_of_packedObjective_eq_of_allPackedNonneg
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    (((((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤ (μ : EReal)) := by
  exact
    (originalObjective_le_pair_of_packedObjective_eq_of_allPackedNonneg
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hpacked_nonneg).2

/-- transporting a packed decoded objective equality and
nonnegative vertical singleton coefficient yields the decoded original-objective bound in
both `ℝ` and `EReal`. -/
private lemma transport_originalCoeffs_of_packedDecode
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1))) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) ∧
      (((((∑ i : Fin k, aFix i * αLeft i) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤
          (μ : EReal)) := by
  exact
    originalObjective_le_pair_of_packedObjective_eq
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hvertical_nonneg

/-- transporting a packed decoded objective equality together
with nonnegativity of all packed right-block coefficients yields the decoded original-objective
bound in both `ℝ` and `EReal`. -/
private lemma transport_originalCoeffs_of_packedDecode_of_allPackedNonneg
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) ∧
      (((((∑ i : Fin k, aFix i * αLeft i) +
        (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤
          (μ : EReal)) := by
  have hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1)) :=
    verticalSingleton_nonneg_of_allPackedNonneg
      (bFix := bFix) hpacked_nonneg
  exact
    transport_originalCoeffs_of_packedDecode
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hvertical_nonneg

/-- transporting packed decoded objective data together
with nonnegativity of all packed right-block coefficients yields the decoded original-objective
bound in `ℝ`. -/
private lemma transport_originalCoeffs_le_of_packedDecode_of_allPackedNonneg
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) := by
  exact
    (transport_originalCoeffs_of_packedDecode_of_allPackedNonneg
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hpacked_nonneg).1

/-- transporting packed decoded objective data together
with nonnegativity of all packed right-block coefficients yields the decoded original-objective
bound after coercion to `EReal`. -/
private lemma transport_originalCoeffs_leEReal_of_packedDecode_of_allPackedNonneg
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hpacked_nonneg : ∀ i : Fin (1 + (m - k)), 0 ≤ bFix i) :
    (((((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤
        (μ : EReal)) := by
  exact
    (transport_originalCoeffs_of_packedDecode_of_allPackedNonneg
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hpacked_nonneg).2

/-- if the packed objective equals `μ` and the vertical singleton
coefficient is nonnegative, then the decoded original objective is at most `μ` in `ℝ`. -/
private lemma originalObjective_le_of_packedObjective_eq
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1))) :
    ((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j) ≤ μ) := by
  exact
    (originalObjective_le_pair_of_packedObjective_eq
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hvertical_nonneg).1

/-- if the packed objective equals `μ` and the vertical singleton
coefficient is nonnegative, then the decoded original objective is at most `μ` after coercion to
`EReal`. -/
private lemma originalObjective_leEReal_of_packedObjective_eq
    {k m : ℕ}
    (aFix : Fin k → ℝ)
    (bFix : Fin (1 + (m - k)) → ℝ)
    (αLeft : Fin k → ℝ)
    (αRight : Fin (m - k) → ℝ)
    {μ : ℝ}
    (hpacked_eq :
      (∑ i : Fin (k + (1 + (m - k))),
        (Fin.append aFix bFix i) *
          (Fin.append αLeft (Fin.append (fun _ : Fin 1 => (1 : ℝ)) αRight) i)) = μ)
    (hvertical_nonneg : 0 ≤ bFix (Fin.castAdd (m - k) (0 : Fin 1))) :
    (((((∑ i : Fin k, aFix i * αLeft i) +
      (∑ j : Fin (m - k), bFix (Fin.natAdd 1 j) * αRight j)) : ℝ) : EReal) ≤ (μ : EReal)) := by
  exact
    (originalObjective_le_pair_of_packedObjective_eq
      (aFix := aFix) (bFix := bFix) (αLeft := αLeft) (αRight := αRight)
      (μ := μ) hpacked_eq hvertical_nonneg).2

end PolyhedralConvexFunction
