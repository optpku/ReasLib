/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.GeometricMean.Hessian
public import ReasLib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.FunctionOn

/-!
# Convexity of the negative geometric mean

In positive dimension, the negative geometric mean is convex on the
nonnegative orthant. The proof extends the convexity on the positive
orthant to the boundary by continuity. The extended-real function
defined by assigning positive infinity outside the nonnegative orthant
has that orthant as its effective domain and is convex.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4.
-/

public section

open scoped BigOperators

/-- Convexity of the negative geometric mean on the nonnegative orthant. -/
lemma convexOn_negGeomMean_nonneg {n : Nat} (hn : n ≠ 0) :
    ConvexOn ℝ {x | ∀ i, 0 ≤ x i}
      (fun x : Fin n → Real =>
        -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) := by
  classical
  let g : (Fin n → Real) → Real :=
    fun x => -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))
  have hconv_pos : ConvexOn ℝ {x | ∀ i, 0 < x i} g :=
    Real.convexOn_negGeometricMean_pos (n := n) hn
  have hcont :
      ContinuousOn g (closure {x : Fin n → Real | ∀ i, 0 < x i}) := by
    simpa [closure_posOrthant_eq_nonneg, g] using
      (Real.continuousOn_negGeometricMean_nonneg (n := n))
  have hconv_closure :
      ConvexOn ℝ (closure {x : Fin n → Real | ∀ i, 0 < x i}) g :=
    ConvexOn.closure_of_continuousOn (C := {x | ∀ i, 0 < x i}) (f := g) hconv_pos hcont
  simpa [closure_posOrthant_eq_nonneg, g] using hconv_closure

/-- The effective domain of the negative geometric mean is the nonnegative orthant. -/
lemma effectiveDomain_negativeGeometricMean {n : Nat} :
    effectiveDomain Set.univ (fun x : Fin n → Real =>
      if (∀ i, 0 ≤ x i) then
        (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real))) : EReal)
      else (⊤ : EReal)) = {x | ∀ i, 0 ≤ x i} := by
  classical
  rw [effectiveDomain_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  by_cases hx : ∀ i, 0 ≤ x i
  · rw [ite_eq_left hx, ← EReal.coe_neg]
    exact ⟨fun _ => hx, fun _ => EReal.coe_lt_top _⟩
  · simp [hx]

/-- The negative geometric mean extended by `⊤` outside the nonnegative orthant is convex. -/
lemma convexFunction_negativeGeometricMean {n : Nat} :
    (let f : (Fin n → Real) → EReal :=
      fun x =>
        if (∀ i, 0 ≤ x i) then
          (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real))) : EReal)
        else (⊤ : EReal);
      ConvexFunction f) := by
  classical
  let C : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}
  let g : (Fin n → ℝ) → ℝ := fun x =>
    -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : ℝ)))
  have hg : ConvexOn ℝ C g := by
    by_cases hzero : n = 0
    · subst n
      have hC : C = Set.univ := by
        ext x
        simp [C]
      have hgconst : g = fun _ : Fin 0 → ℝ => (-1 : ℝ) := by
        funext x
        simp [g]
      rw [hC, hgconst]
      exact convexOn_const _ convex_univ
    · exact convexOn_negGeomMean_nonneg hzero
  change ConvexFunctionOn Set.univ _
  convert convexFunctionOn_univ_if_top (C := C) (g := g) hg using 1
  funext x
  by_cases hx : ∀ i, 0 ≤ x i <;> simp [C, g, hx, EReal.coe_neg]
