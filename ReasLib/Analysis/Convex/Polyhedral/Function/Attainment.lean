/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function.EpigraphRepresentations
public import ReasLib.Analysis.Convex.Polyhedral.Epigraph
import ReasLib.Data.EReal.Infimum
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

/-!
# Attainment in finitely generated convex functions

In a finitely generated representation of a convex function, every finite
function value is attained by a feasible coefficient vector. The objective
values form a closed set in the real line, which puts a finite infimum in
that set.

The module combines attainment with the equivalence between polyhedrality
and finite generation and with closedness of proper polyhedral convex
functions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

public section

open scoped BigOperators Matrix

namespace PolyhedralConvexFunction

/-- Nonemptiness of the objective-value set gives one
admissible coefficient vector. -/
private lemma exists_feasible_of_objective_nonempty
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ}
    (hSnonempty :
      ({r : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r = ((∑ i, lam i * α i : ℝ) : EReal)}).Nonempty) :
    ∃ (lam : Fin m → ℝ) (r : EReal),
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i) ∧
      r = ((∑ i, lam i * α i : ℝ) : EReal) := by
  rcases hSnonempty with ⟨r, hr⟩
  rcases hr with ⟨lam, hlin, hnorm, hnonneg, hobj⟩
  exact ⟨lam, r, hlin, hnorm, hnonneg, hobj⟩

/-- The objective-value set equals the image of the feasible
coefficient set under the linear objective map (cast to `EReal`). -/
private lemma objectiveValues_eq_image
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ} :
    {r' : EReal |
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        r' = ((∑ i, lam i * α i : ℝ) : EReal)} =
      (fun lam : Fin m → ℝ => ((∑ i, lam i * α i : ℝ) : EReal)) ''
        {lam : Fin m → ℝ |
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i)} := by
  ext r'
  constructor
  · intro hr
    rcases hr with ⟨lam, hlin, hnorm, hnonneg, hobj⟩
    refine ⟨lam, ?_, hobj.symm⟩
    exact ⟨hlin, hnorm, hnonneg⟩
  · intro hr
    rcases hr with ⟨lam, hfeas, hobj⟩
    rcases hfeas with ⟨hlin, hnorm, hnonneg⟩
    exact ⟨lam, hlin, hnorm, hnonneg, hobj.symm⟩

/-- Continuity of the coefficient objective map into `EReal`. -/
private lemma continuous_coe_objective
    {m : ℕ} {α : Fin m → ℝ} :
    Continuous (fun lam : Fin m → ℝ => ((∑ i, lam i * α i : ℝ) : EReal)) := by
  have hcont_real :
      Continuous (fun lam : Fin m → ℝ => (∑ i, lam i * α i : ℝ)) := by
    exact
      continuous_finsetSum Finset.univ (by
        intro i hi
        exact (continuous_apply i).mul continuous_const)
  exact continuous_coe_real_ereal.comp hcont_real

/-- Compactness of the feasible coefficient set implies
closedness of the objective-value set. -/
private lemma isClosed_objectiveValues_of_isCompact
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ}
    (hcompact_feasible :
      IsCompact
        {lam : Fin m → ℝ |
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i)}) :
    IsClosed
      {r' : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r' = ((∑ i, lam i * α i : ℝ) : EReal)} := by
  have hcont_obj :
      Continuous (fun lam : Fin m → ℝ => ((∑ i, lam i * α i : ℝ) : EReal)) :=
    continuous_coe_objective (m := m) (α := α)
  have himage_compact :
      IsCompact
        ((fun lam : Fin m → ℝ => ((∑ i, lam i * α i : ℝ) : EReal)) ''
          {lam : Fin m → ℝ |
            (∀ j, (∑ i, lam i * a i j) = x j) ∧
            (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
              (fun i => lam i)) = 1 ∧
            (∀ i, 0 ≤ lam i)}) :=
    hcompact_feasible.image hcont_obj
  have himage_closed :
      IsClosed
        ((fun lam : Fin m → ℝ => ((∑ i, lam i * α i : ℝ) : EReal)) ''
          {lam : Fin m → ℝ |
            (∀ j, (∑ i, lam i * a i j) = x j) ∧
            (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
              (fun i => lam i)) = 1 ∧
            (∀ i, 0 ≤ lam i)}) :=
    himage_compact.isClosed
  have hEq :
      {r' : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r' = ((∑ i, lam i * α i : ℝ) : EReal)} =
        (fun lam : Fin m → ℝ => ((∑ i, lam i * α i : ℝ) : EReal)) ''
          {lam : Fin m → ℝ |
            (∀ j, (∑ i, lam i * a i j) = x j) ∧
            (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
              (fun i => lam i)) = 1 ∧
            (∀ i, 0 ≤ lam i)} :=
    objectiveValues_eq_image
      (n := n) (k := k) (m := m) (a := a) (α := α) (x := x)
  rw [hEq]
  exact himage_closed

/-- Finite generation of the feasible coefficient set implies
closedness of the associated real objective-value set. -/
private lemma isClosed_real_objectiveValues_of_finitelyGenerated
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ}
    (hfg_feasible :
      IsFinitelyGeneratedConvexSet m
        {lam : Fin m → ℝ |
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i)}) :
    IsClosed
      {q : ℝ |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          q = (∑ i, lam i * α i : ℝ)} := by
  let F : Set (Fin m → ℝ) :=
    {lam : Fin m → ℝ |
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i)}
  let T : Set ℝ :=
    {q : ℝ |
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        q = (∑ i, lam i * α i : ℝ)}
  let objectiveToReal : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, α i • LinearMap.proj i
  let realToFin1 : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
    LinearMap.pi (fun _ : Fin 1 => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  let objectiveToFin1 : (Fin m → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    realToFin1.comp objectiveToReal
  have hObjectiveEval :
      ∀ lam : Fin m → ℝ, objectiveToReal lam = (∑ i, lam i * α i : ℝ) := by
    intro lam
    calc
      objectiveToReal lam = ∑ i, α i * lam i := by
            simp [objectiveToReal]
      _ = ∑ i, lam i * α i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
  have hfgF : IsFinitelyGeneratedConvexSet m F := by
    simpa [F] using hfg_feasible
  have hfg_image : IsFinitelyGeneratedConvexSet 1 (objectiveToFin1 '' F) :=
    hfgF.linear_image objectiveToFin1
  have hpoly_image : IsPolyhedralConvexSet 1 (objectiveToFin1 '' F) :=
    hfg_image.isPolyhedral
  have hclosed_image : IsClosed (objectiveToFin1 '' F) :=
    hpoly_image.closed_finite_faces.1
  let embedRealToFin1 : ℝ → Fin 1 → ℝ := fun q _ => q
  have hEmbed_continuous : Continuous embedRealToFin1 :=
    continuous_pi (fun _ => continuous_id)
  have hT_eq_preimage : T = embedRealToFin1 ⁻¹' (objectiveToFin1 '' F) := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨lam, hlin, hnorm, hnonneg, hqObj⟩
      change embedRealToFin1 q ∈ objectiveToFin1 '' F
      refine ⟨lam, ?_, ?_⟩
      · exact ⟨hlin, hnorm, hnonneg⟩
      · funext i
        simp [embedRealToFin1, objectiveToFin1, realToFin1, hObjectiveEval, hqObj]
    · intro hq
      change embedRealToFin1 q ∈ objectiveToFin1 '' F at hq
      rcases hq with ⟨lam, hlamF, hEqFun⟩
      rcases hlamF with ⟨hlin, hnorm, hnonneg⟩
      have hqObj : q = (∑ i, lam i * α i : ℝ) := by
        have hEval := congrArg (fun u : Fin 1 → ℝ => u 0) hEqFun
        exact (by
          simpa [embedRealToFin1, objectiveToFin1, realToFin1, hObjectiveEval] using hEval.symm)
      exact ⟨lam, hlin, hnorm, hnonneg, hqObj⟩
  change IsClosed T
  rw [hT_eq_preimage]
  exact hclosed_image.preimage hEmbed_continuous

/-- The feasible coefficient set for fixed `x` is finitely
generated because it is the solution set of finitely many linear equalities and inequalities. -/
private lemma finitelyGenerated_feasibleCoeffs
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {x : Fin n → ℝ} :
    IsFinitelyGeneratedConvexSet m
      {lam : Fin m → ℝ |
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i)} := by
  let F : Set (Fin m → ℝ) :=
    {lam : Fin m → ℝ |
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i)}
  let aEq : Fin (n + 1) → Fin m → ℝ :=
    Fin.cases (fun i : Fin m => if (i : ℕ) < k then (1 : ℝ) else 0)
      (fun j : Fin n => fun i : Fin m => a i j)
  let αEq : Fin (n + 1) → ℝ :=
    Fin.cases (1 : ℝ) (fun j : Fin n => x j)
  let bIneq : Fin m → Fin m → ℝ :=
    fun i j => if j = i then (-1 : ℝ) else 0
  let βIneq : Fin m → ℝ := fun _ => 0
  have hpoly_system :
      IsPolyhedralConvexSet m
        {lam : Fin m → ℝ |
          (∀ t, lam ⬝ᵥ aEq t = αEq t) ∧
          (∀ i, lam ⬝ᵥ bIneq i ≤ βIneq i)} := by
    simpa [βIneq] using
      (polyhedralConvexSet_solutionSet_linearEq_and_inequalities
        m (n + 1) m aEq αEq bIneq βIneq)
  have hF_eq_system :
      F =
        {lam : Fin m → ℝ |
          (∀ t, lam ⬝ᵥ aEq t = αEq t) ∧
          (∀ i, lam ⬝ᵥ bIneq i ≤ βIneq i)} := by
    ext lam
    simp [F, aEq, αEq, bIneq, βIneq, dotProduct, Finset.sum_filter,
      Fin.forall_fin_succ, and_left_comm, and_assoc]
  have hpolyF : IsPolyhedralConvexSet m F := by
    simpa [hF_eq_system] using hpoly_system
  have hconvF : Convex ℝ F :=
    hpolyF.convex
  have hTFAE :
      [IsPolyhedralConvexSet m F,
          (IsClosed F ∧ {C' : Set (Fin m → ℝ) | IsFace (𝕜 := ℝ) F C'}.Finite),
        IsFinitelyGeneratedConvexSet m F].TFAE :=
    polyhedral_closed_finiteFaces_finitelyGenerated_equiv (n := m) (C := F) hconvF
  exact (hTFAE.out 1 3).1 hpolyF

/-- Closedness of the real objective-value set attached to one
finitely generated representation at fixed `x`. -/
private lemma isClosed_real_objectiveValues
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ} :
    IsClosed
      {q : ℝ |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          q = (∑ i, lam i * α i : ℝ)} := by
  let F : Set (Fin m → ℝ) :=
    {lam : Fin m → ℝ |
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i)}
  have hfg_feasible : IsFinitelyGeneratedConvexSet m F := by
    simpa [F] using
      finitelyGenerated_feasibleCoeffs
        (n := n) (k := k) (m := m) (a := a) (x := x)
  simpa [F] using
    isClosed_real_objectiveValues_of_finitelyGenerated
      (n := n) (k := k) (m := m) (a := a) (α := α) (x := x)
      hfg_feasible

/-- If the infimum of the objective-value set is a finite real,
then that real value belongs to the objective-value set. -/
private lemma coe_mem_objectiveValues_of_sInf_eq
    {n k m : ℕ} {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ} {r : ℝ}
    (hsInf_real :
      sInf {r' : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r' = ((∑ i, lam i * α i : ℝ) : EReal)} = (r : EReal)) :
    (r : EReal) ∈
      {r' : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r' = ((∑ i, lam i * α i : ℝ) : EReal)} := by
  let Sx : Set EReal :=
    {r' : EReal |
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        r' = ((∑ i, lam i * α i : ℝ) : EReal)}
  let T : Set ℝ :=
    {q : ℝ |
      ∃ (lam : Fin m → ℝ),
        (∀ j, (∑ i, lam i * a i j) = x j) ∧
        (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
          (fun i => lam i)) = 1 ∧
        (∀ i, 0 ≤ lam i) ∧
        q = (∑ i, lam i * α i : ℝ)}
  have hSx_eq_coeImage_T :
      Sx = (fun q : ℝ => (q : EReal)) '' T := by
    ext z
    constructor
    · intro hz
      rcases hz with ⟨lam, hlin, hnorm, hnonneg, hzobj⟩
      refine ⟨(∑ i, lam i * α i : ℝ), ?_, ?_⟩
      · exact ⟨lam, hlin, hnorm, hnonneg, rfl⟩
      · simp [hzobj]
    · intro hz
      rcases hz with ⟨q, hqT, hzq⟩
      rcases hqT with ⟨lam, hlin, hnorm, hnonneg, hqobj⟩
      have hzobj : z = ((∑ i, lam i * α i : ℝ) : EReal) := by
        calc
          z = (q : EReal) := hzq.symm
          _ = ((∑ i, lam i * α i : ℝ) : EReal) := by simp [hqobj]
      exact ⟨lam, hlin, hnorm, hnonneg, hzobj⟩
  have hsInf_real_Sx : sInf Sx = (r : EReal) := by
    simpa [Sx] using hsInf_real
  have hSx_nonempty : Sx.Nonempty :=
    EReal.nonempty_of_sInf_eq_coe hsInf_real_Sx
  have hT_nonempty : T.Nonempty := by
    rcases hSx_nonempty with ⟨z, hz⟩
    rcases hz with ⟨lam, hlin, hnorm, hnonneg, hzobj⟩
    refine ⟨(∑ i, lam i * α i : ℝ), ?_⟩
    exact ⟨lam, hlin, hnorm, hnonneg, rfl⟩
  have hT_bddBelow : BddBelow T := by
    refine ⟨r, ?_⟩
    intro q hqT
    have hqSx : (q : EReal) ∈ Sx := by
      have hqImage : (q : EReal) ∈ (fun q : ℝ => (q : EReal)) '' T :=
        ⟨q, hqT, rfl⟩
      simpa [hSx_eq_coeImage_T] using hqImage
    have hsInf_le_qE : sInf Sx ≤ (q : EReal) := sInf_le hqSx
    have hr_le_qE : (r : EReal) ≤ (q : EReal) := by
      simpa [hsInf_real_Sx] using hsInf_le_qE
    exact (EReal.coe_le_coe_iff).1 hr_le_qE
  have hsInf_coeImage_T :
      (sInf ((fun q : ℝ => (q : EReal)) '' T) : EReal) = (sInf T : ℝ) :=
    sInf_coe_image_eq_sInf_real
      hT_nonempty hT_bddBelow
  have hsInfT_eq_rE : ((sInf T : ℝ) : EReal) = (r : EReal) := by
    calc
      ((sInf T : ℝ) : EReal)
          = sInf ((fun q : ℝ => (q : EReal)) '' T) := by
              exact hsInf_coeImage_T.symm
      _ = sInf Sx := by simp [hSx_eq_coeImage_T]
      _ = (r : EReal) := hsInf_real_Sx
  have hsInfT_eq_r : sInf T = r := by
    exact EReal.coe_injective hsInfT_eq_rE
  have hT_closed : IsClosed T := by
    simpa [T] using
      isClosed_real_objectiveValues
        (n := n) (k := k) (m := m) (a := a) (α := α) (x := x)
  have hsInf_mem_T : sInf T ∈ T :=
    IsClosed.csInf_mem hT_closed hT_nonempty hT_bddBelow
  have hr_mem_T : r ∈ T := by
    simpa [hsInfT_eq_r] using hsInf_mem_T
  rcases hr_mem_T with ⟨lam, hlin, hnorm, hnonneg, hrobj⟩
  have hrobjE : (r : EReal) = ((∑ i, lam i * α i : ℝ) : EReal) := by
    simp [hrobj]
  exact ⟨lam, hlin, hnorm, hnonneg, hrobjE⟩

/-- Membership of the finite infimum value in the objective set
gives coefficients attaining exactly `f x`. -/
private lemma exists_feasible_of_objective_mem
    {n k m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin n → ℝ} {α : Fin m → ℝ} {x : Fin n → ℝ} {r : ℝ}
    (hrfx : f x = (r : EReal))
    (hrmem :
      (r : EReal) ∈
        {r' : EReal |
          ∃ (lam : Fin m → ℝ),
            (∀ j, (∑ i, lam i * a i j) = x j) ∧
            (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
              (fun i => lam i)) = 1 ∧
            (∀ i, 0 ≤ lam i) ∧
            r' = ((∑ i, lam i * α i : ℝ) : EReal)}) :
    ∃ (lam : Fin m → ℝ),
      (∀ j, (∑ i, lam i * a i j) = x j) ∧
      (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
        (fun i => lam i)) = 1 ∧
      (∀ i, 0 ≤ lam i) ∧
      f x = ((∑ i, lam i * α i : ℝ) : EReal) := by
  rcases hrmem with ⟨lam, hlin, hnorm, hnonneg, hobj⟩
  refine ⟨lam, hlin, hnorm, hnonneg, ?_⟩
  calc
    f x = (r : EReal) := hrfx
    _ = ((∑ i, lam i * α i : ℝ) : EReal) := by simpa using hobj

/-- In a fixed finite-generation representation, finite values are
attained by admissible coefficients. -/
lemma exists_feasibleCoeffs_of_finiteValue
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
              r = ((∑ i, lam i * α i : ℝ) : EReal)}) :
    ∀ x,
      (∃ r : ℝ, f x = (r : EReal)) →
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          f x = ((∑ i, lam i * α i : ℝ) : EReal) := by
  intro x hxfinite
  rcases hxfinite with ⟨r, hrfx⟩
  have hsInf_real :
      sInf {r' : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r' = ((∑ i, lam i * α i : ℝ) : EReal)} = (r : EReal) := by
    calc
      sInf {r' : EReal |
        ∃ (lam : Fin m → ℝ),
          (∀ j, (∑ i, lam i * a i j) = x j) ∧
          (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
            (fun i => lam i)) = 1 ∧
          (∀ i, 0 ≤ lam i) ∧
          r' = ((∑ i, lam i * α i : ℝ) : EReal)} = f x := by
            exact (hrepr x).symm
      _ = (r : EReal) := hrfx
  have hrmem :
      (r : EReal) ∈
        {r' : EReal |
          ∃ (lam : Fin m → ℝ),
            (∀ j, (∑ i, lam i * a i j) = x j) ∧
            (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
              (fun i => lam i)) = 1 ∧
            (∀ i, 0 ≤ lam i) ∧
            r' = ((∑ i, lam i * α i : ℝ) : EReal)} :=
    coe_mem_objectiveValues_of_sInf_eq
      (n := n) (k := k) (m := m) (a := a) (α := α) (x := x) (r := r) hsInf_real
  exact
    exists_feasible_of_objective_mem
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α) (x := x) (r := r)
      hrfx hrmem

/-- A finitely generated representation can be unpacked
into coefficients data together with pointwise attainment for every finite value. -/
lemma _root_.IsFinitelyGeneratedConvexFunction.exists_representation_with_attainment
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hfgen : IsFinitelyGeneratedConvexFunction n f) :
    ∃ (k m : ℕ) (a : Fin m → Fin n → ℝ) (α : Fin m → ℝ),
      k ≤ m ∧
        (∀ x,
          f x =
            sInf {r : EReal |
              ∃ (lam : Fin m → ℝ),
                (∀ j, (∑ i, lam i * a i j) = x j) ∧
                (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                  (fun i => lam i)) = 1 ∧
                (∀ i, 0 ≤ lam i) ∧
                r = ((∑ i, lam i * α i : ℝ) : EReal)}) ∧
        (∀ x,
          (∃ r : ℝ, f x = (r : EReal)) →
            ∃ (lam : Fin m → ℝ),
              (∀ j, (∑ i, lam i * a i j) = x j) ∧
              (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                (fun i => lam i)) = 1 ∧
              (∀ i, 0 ≤ lam i) ∧
              f x = ((∑ i, lam i * α i : ℝ) : EReal)) := by
  rcases
    PolyhedralConvexFunction.unpack_finitelyGeneratedData
      (n := n) (f := f) hfgen with
    ⟨k, m, a, α, hk, hrepr⟩
  refine ⟨k, m, a, α, hk, hrepr, ?_⟩
  intro x hxfinite
  exact
    exists_feasibleCoeffs_of_finiteValue
      (n := n) (k := k) (m := m) (f := f) (a := a) (α := α)
      hrepr x hxfinite

/-- A convex function is polyhedral iff it is finitely generated; such a
function, if proper, is closed; and in the finitely generated representation the infimum at
`x`, when finite, is attained by some coefficients `λ`. -/
theorem iff_finitelyGenerated_and_closed_and_attainment
    (n : ℕ) (f : (Fin n → ℝ) → EReal) :
    (IsPolyhedralConvexFunction n f ↔ IsFinitelyGeneratedConvexFunction n f) ∧
      (IsPolyhedralConvexFunction n f →
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f →
        ERealFunction.ClosedConvexFunction f) ∧
      (IsFinitelyGeneratedConvexFunction n f →
        ∃ (k m : ℕ) (a : Fin m → Fin n → ℝ) (α : Fin m → ℝ),
          k ≤ m ∧
            (∀ x,
              f x =
                sInf {r : EReal |
                  ∃ (lam : Fin m → ℝ),
                    (∀ j, (∑ i, lam i * a i j) = x j) ∧
                    (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                      (fun i => lam i)) = 1 ∧
                    (∀ i, 0 ≤ lam i) ∧
                    r = ((∑ i, lam i * α i : ℝ) : EReal)}) ∧
            (∀ x,
              (∃ r : ℝ, f x = (r : EReal)) →
                ∃ (lam : Fin m → ℝ),
                  (∀ j, (∑ i, lam i * a i j) = x j) ∧
                (Finset.sum (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k))
                  (fun i => lam i)) = 1 ∧
                (∀ i, 0 ≤ lam i) ∧
                f x = ((∑ i, lam i * α i : ℝ) : EReal))) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hfpoly
      exact hfpoly.finitelyGenerated
    · intro hfgen
      exact hfgen.isPolyhedral
  · intro hfpoly hfproper
    exact hfpoly.closed_of_proper hfproper
  · intro hfgen
    exact
      hfgen.exists_representation_with_attainment

end PolyhedralConvexFunction
