/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Composition
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.Operations
public import ReasLib.Analysis.Calculus.ContDiff.SupportBounds

public section

/-!
# Support of finite Taylor jet coefficients

Outside the topological support of a function, its derivative-constructed jet vanishes
coefficientwise. These equalities let support arguments work directly with coefficients,
including for compactly supported maps, without unfolding factorial normalization.
For formal composition with a zero-extended inner jet, a single vanishing block
annihilates the branch, even beyond the truncation order.
-/

namespace FiniteTaylorJet

universe u v

variable {F : Type u} {G : Type v}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Outside the topological support of `f`, every retained coefficient of its
derivative-constructed finite Taylor jet is the zero multilinear map. -/
theorem coeff_ofFunction_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → F) (x : E) (n : Fin (m + 1))
    (hx : x ∉ tsupport f) :
    (ofFunction ℝ m f x).coeff n = 0 := by
  rw [coeff_ofFunction,
    iteratedFDeriv_eq_zero_of_notMem_tsupport f (n : ℕ) hx, smul_zero]

/-- Outside the topological support of `f`, each retained coefficient of its
derivative-constructed finite Taylor jet evaluates to zero on every tuple of directions. -/
theorem coeff_ofFunction_apply_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → F) (x : E) (n : Fin (m + 1))
    (v : Fin (n : ℕ) → E) (hx : x ∉ tsupport f) :
    (ofFunction ℝ m f x).coeff n v = 0 := by
  rw [coeff_ofFunction_eq_zero_of_notMem_tsupport f x n hx, _root_.zero_apply]

/-- Outside the topological support of `f`, its zero-extended finite Taylor jet
as the inner series makes every positive-degree formal composition branch vanish. -/
theorem compAlongComposition_ofFunction_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (q : FormalMultilinearSeries ℝ F G)
    (f : E → F) (x : E) (c : Composition n)
    (hn : 0 < n) (hx : x ∉ tsupport f) :
    q.compAlongComposition
        (ofFunction ℝ m f x).toFormalMultilinearSeries c = 0 := by
  have hlength_pos : 0 < c.length := c.length_pos_of_pos hn
  let i : Fin c.length := ⟨0, hlength_pos⟩
  have hblock_pos : 0 < c.blocksFun i :=
    lt_of_lt_of_le Nat.zero_lt_one (c.one_le_blocksFun i)
  have hinner :
      (ofFunction ℝ m f x).toFormalMultilinearSeries (c.blocksFun i) = 0 := by
    by_cases hle : c.blocksFun i ≤ m
    · rw [toFormalMultilinearSeries_coeff_of_le
        (ofFunction ℝ m f x) hle]
      exact coeff_ofFunction_eq_zero_of_notMem_tsupport f x
        ⟨c.blocksFun i, Nat.lt_succ_of_le hle⟩ hx
    · rw [toFormalMultilinearSeries_coeff_of_lt _ (Nat.lt_of_not_ge hle)]
  exact FormalMultilinearSeries.compAlongComposition_eq_zero_of_inner_coeff_eq_zero q
    (ofFunction ℝ m f x).toFormalMultilinearSeries c i hinner

/-- Outside the topological support of the inner function `f`, each positive retained
coefficient of the composition of `Q` with the finite Taylor jet of `f` is zero. -/
theorem coeff_comp_ofFunction_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (Q : FiniteTaylorJet ℝ F G m)
    (f : E → F) (x : E) (hn : 0 < n) (hnm : n ≤ m)
    (hx : x ∉ tsupport f) :
    (FiniteTaylorJet.comp Q (FiniteTaylorJet.ofFunction ℝ m f x)).coeff
        ⟨n, Nat.lt_succ_of_le hnm⟩ = 0 := by
  rw [FiniteTaylorJet.coeff_comp, FormalMultilinearSeries.comp]
  apply Finset.sum_eq_zero
  intro c _hc
  exact compAlongComposition_ofFunction_eq_zero_of_notMem_tsupport
    Q.toFormalMultilinearSeries f x c hn hx

/-- Outside the topological support of the outer function `f`, each positive retained
coefficient of the composition of its finite Taylor jet with `P` is zero. -/
theorem coeff_comp_ofFunction_outer_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (f : F → G) (x : F)
    (P : FiniteTaylorJet ℝ E F m) (hn : 0 < n) (hnm : n ≤ m)
    (hx : x ∉ tsupport f) :
    (FiniteTaylorJet.comp (FiniteTaylorJet.ofFunction ℝ m f x) P).coeff
        ⟨n, Nat.lt_succ_of_le hnm⟩ = 0 := by
  rw [FiniteTaylorJet.coeff_comp, FormalMultilinearSeries.comp]
  apply Finset.sum_eq_zero
  intro c _hc
  have hlength_pos : 0 < c.length := c.length_pos_of_pos hn
  have hlength_le_n : c.length ≤ n := c.length_le
  have hlength_le_m : c.length ≤ m := hlength_le_n.trans hnm
  have houter :
      (FiniteTaylorJet.ofFunction ℝ m f x).toFormalMultilinearSeries c.length = 0 := by
    rw [toFormalMultilinearSeries_coeff_of_le
      (FiniteTaylorJet.ofFunction ℝ m f x) hlength_le_m]
    exact coeff_ofFunction_eq_zero_of_notMem_tsupport f x
      ⟨c.length, Nat.lt_succ_of_le hlength_le_m⟩ hx
  exact FormalMultilinearSeries.compAlongComposition_eq_zero_of_outer_coeff_eq_zero
    (FiniteTaylorJet.ofFunction ℝ m f x).toFormalMultilinearSeries
    P.toFormalMultilinearSeries c houter

end FiniteTaylorJet
