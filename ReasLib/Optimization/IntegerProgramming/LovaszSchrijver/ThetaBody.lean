/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijverFRAC
public import ReasLib.Optimization.IntegerProgramming.ThetaBody
import Mathlib.Tactic.Linarith

/-!
# From semidefinite Lovász–Schrijver witnesses to the theta body

The semidefinite Lovász–Schrijver relaxation of the fractional
stable-set region of a graph is contained in its theta body.
A Lovász–Schrijver witness supplies the positive semidefinite matrix
and the required diagonal entries. The fractional stable-set
constraints force the entries corresponding to edges to vanish.
For graphs on `Fin n`, the result also follows by reindexing the
usual lifted matrix as a theta-body witness.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.3.
-/

public section

open scoped LovaszSchrijverNotation Matrix

section FiniteWitness

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- A positive semidefinite Lovász–Schrijver matrix for `FRAC(G)` with first column `(1, x)`
is a theta-body witness for `x` after reindexing by `Option.elim' 0 Fin.succ`. -/
theorem IsLovaszSchrijverMatrix.isThetaBodyWitness_of_frac
    {x : Fin n → ℝ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : IsLovaszSchrijverMatrix (FRAC(G)) Y)
    (hYpsd : Y.PosSemidef)
    (hfirst : Y *ᵥ Pi.single 0 1 = homogenized_point x) :
    (Y.submatrix (Option.elim' 0 Fin.succ) (Option.elim' 0 Fin.succ)).IsThetaBodyWitness G x := by
  have hYmatrix := hY
  rw [isLovaszSchrijverMatrix_iff] at hYmatrix
  rcases hYmatrix with ⟨hSymm, -, -, hdiag⟩
  let e : Option (Fin n) → Fin (n + 1) := Option.elim' 0 Fin.succ
  have hsymm_entry {a b : Fin (n + 1)} : Y a b = Y b a := by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hSymm a) b).symm
  have hfirst_zero : Y 0 0 = 1 := by
    -- The first lifted column is exactly the homogenized point `(1, x)`.
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point] using
      congrArg (fun z ↦ z 0) hfirst
  have hfirst_tail (v : Fin n) : Y v.succ 0 = x v := by
    -- Reading a tail coordinate recovers the corresponding entry of `x`.
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, homogenized_point] using
      congrArg (fun z ↦ z v.succ) hfirst
  refine Matrix.IsThetaBodyWitness.mk (G := G) ?_ ?_ ?_ ?_ ?_
  · -- Positive semidefiniteness survives the reindexing to `Option (Fin n)`.
    simpa [e] using hYpsd.submatrix e
  · -- The `none, none` entry is the top-left entry of the lifted witness.
    simpa [Matrix.submatrix_apply, e] using hfirst_zero
  · intro v
    -- The `none` row becomes the vector `x`.
    calc
      Y.submatrix e e none (some v) = Y 0 v.succ := by simp [Matrix.submatrix_apply, e]
      _ = Y v.succ 0 := hsymm_entry
      _ = x v := hfirst_tail v
  · intro v
    -- The diagonal identity of the Lovasz-Schrijver witness matches the theta-body diagonal.
    calc
      Y.submatrix e e (some v) (some v) = Y v.succ v.succ := by
        simp [Matrix.submatrix_apply, e]
      _ = Y v.succ 0 := hdiag v
      _ = x v := hfirst_tail v
  · intro u v huv
    -- Edge entries vanish by the graph-specific matrix lemma proved above.
    simpa [Matrix.submatrix_apply, e] using
      IsLovaszSchrijverMatrix.edge_entry_eq_zero_of_frac
        (G := G) (Y := Y) hY huv

end FiniteWitness

/-- For any graph `G`, the semidefinite Lovász–Schrijver relaxation of the fractional
stable-set polytope is contained in the theta body. -/
theorem SimpleGraph.lovaszSchrijverNPlusFrac_subset_theta_body {V : Type}
    (G : SimpleGraph V) :
    G.lovaszSchrijverNPlusFrac ⊆ theta_body G := by
  intro x hx
  obtain ⟨Y, hpsd, htop, hdiag, hcols, -, hxcol⟩ :=
    (G.mem_lovaszSchrijverNPlusFrac_iff).mp hx
  have hsymm (i j : Option V) : Y i j = Y j i := by
    simpa using (hpsd.isHermitian.apply i j).symm
  refine ⟨Y, Matrix.IsThetaBodyWitness.mk (G := G) hpsd htop ?_ ?_ ?_⟩
  · intro v
    rw [hsymm none (some v), ← hxcol v]
  · intro v
    rw [← hdiag (some v), ← hxcol v]
  · intro i j hij
    have hcol := (mem_fractional_stable_set_cone_iff G _).mp (hcols j)
    have hnonneg : 0 ≤ Y (some i) (some j) := (hcol.2.1 i).1
    have hedge : Y (some i) (some j) + Y (some j) (some j) ≤ Y none (some j) :=
      hcol.2.2 hij
    rw [← hdiag (some j), hsymm (some j) none] at hedge
    linarith

/-- Applying the semidefinite Lovász–Schrijver operator to `FRAC(G)` for a graph on
`Fin n` yields a relaxation contained in the theta body. -/
theorem lovasz_schrijver_N_plus_frac_subset_theta_body {n : ℕ} (G : SimpleGraph (Fin n)) :
    N₊(FRAC(G)) ⊆ theta_body G := by
  rw [← G.lovaszSchrijverNPlusFrac_eq]
  exact G.lovaszSchrijverNPlusFrac_subset_theta_body
