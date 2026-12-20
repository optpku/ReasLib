/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic
public import ReasLib.Analysis.Calculus.Gradient.Add
public import ReasLib.Analysis.Calculus.Gradient.SMul
public import ReasLib.Analysis.Convex.FarkasMixed

/-!
# Karush–Kuhn–Tucker multipliers

At a differentiable local minimum, suppose every direction annihilating the equality
gradients and giving nonnegative derivatives for the active inequalities belongs to
the positive tangent cone of the feasible set. A mixed Farkas lemma then gives
unrestricted equality multipliers and nonnegative inequality multipliers, with
complementary slackness and zero gradient of the resulting Lagrangian.
-/

@[expose] public section

section

noncomputable section
open Set Finset InnerProductSpace Topology

private lemma sum_extend_zero {κ E : Type*} [Fintype κ] [AddCommMonoid E]
    (p : κ → Prop) [DecidablePred p] (a : {j // p j} → E) :
    (∑ j, if h : p j then a ⟨j,h⟩ else 0) = ∑ j : {j // p j}, a j := by
  classical
  symm
  apply Fintype.sum_of_injective (fun j : {j // p j} => (j:κ)) Subtype.val_injective
  · intro j hj
    have hnot : ¬p j := fun hp => hj ⟨⟨j,hp⟩,rfl⟩
    simp [hnot]
  · intro j
    simp [j.property]

/- A local minimum whose linearized directions lie in the positive tangent cone
has mixed Lagrange multipliers. The displayed vectors are explicit; this
separates constraint qualification from derivative and representation choices. -/
private theorem linearized_multipliers
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] [Fintype κ]
    {f : E → ℝ} {F : Set E} {x : E} {df : E}
    (hmin : IsLocalMinOn f F x) (hd : HasGradientAt f df x)
    (dc : ι → E) (dg : κ → E) (values : κ → ℝ)
    (hCQ : ∀ v : E, (∀ i, inner ℝ (dc i) v = 0) →
      (∀ j, values j = 0 → 0 ≤ inner ℝ (dg j) v) → v ∈ posTangentConeAt F x) :
    ∃ lam : ι → ℝ, ∃ mu : κ → ℝ,
      df = (∑ i, lam i • dc i) + ∑ j, mu j • dg j ∧
      (∀ j, 0 ≤ mu j) ∧ ∀ j, mu j * values j = 0 := by
  classical
  have hnone : ¬∃ φ : StrongDual ℝ E, (∀ i, φ (dc i) = 0) ∧
      (∀ j : {j // values j = 0}, 0 ≤ φ (dg j)) ∧ φ df < 0 := by
    rintro ⟨φ, hc, hg, hf⟩
    let v := (toDual ℝ E).symm φ
    have hv (z : E) : inner ℝ z v = φ z := by
      rw [real_inner_comm]
      exact congrArg (fun q : StrongDual ℝ E => q z) ((toDual ℝ E).apply_symm_apply φ)
    have ht : v ∈ posTangentConeAt F x := hCQ v
      (fun i => by rw [hv]; exact hc i)
      (fun j hj => by rw [hv]; exact hg ⟨j,hj⟩)
    have hn := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt ht
    have hn' : 0 ≤ φ df := by
      change 0 ≤ inner ℝ df v at hn
      simpa only [hv] using hn
    exact (not_lt_of_ge hn') hf
  obtain ⟨lam,mu,hmu,heq⟩ :=
    (farkas_lemma_mixed dc (fun j : {j // values j = 0} => dg j) df).mpr hnone
  let mu' : κ → ℝ := fun j => if hj : values j = 0 then mu ⟨j,hj⟩ else 0
  refine ⟨lam,mu',?_,?_,?_⟩
  · rw [heq]
    congr 1
    symm
    calc
      (∑ j, mu' j • dg j) = ∑ j, if h : values j = 0 then mu ⟨j,h⟩ • dg j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : values j = 0 <;> simp [mu',hj]
      _ = ∑ j : {j // values j = 0}, mu j • dg j :=
        sum_extend_zero (fun j => values j = 0) (fun j => mu j • dg j)
  · intro j
    dsimp [mu']
    split_ifs with hj
    · exact hmu _
    · exact le_rfl
  · intro j
    dsimp [mu']
    split_ifs with hj
    · rw [hj,mul_zero]
    · exact zero_mul _

/- A constraint qualification turns first-order local minimality into mixed KKT
multipliers. Constraint gradients are supplied with derivative evidence, so the
statement does not rely on the total gradient operator at nondifferentiable points. -/
theorem IsLocalMinOn.exists_lagrange_multipliers_of_constraint_qualification
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] [Fintype κ]
    {f : E → ℝ} {F : Set E} {x : E} {df : E}
    (hmin : IsLocalMinOn f F x) (hd : HasGradientAt f df x)
    (c : ι → E → ℝ) (g : κ → E → ℝ) (dc : ι → E) (dg : κ → E)
    (hc : ∀ i, HasGradientAt (c i) (dc i) x)
    (hg : ∀ j, HasGradientAt (g j) (dg j) x)
    (hCQ : ∀ v : E, (∀ i, inner ℝ (dc i) v = 0) →
      (∀ j, g j x = 0 → 0 ≤ inner ℝ (dg j) v) → v ∈ posTangentConeAt F x) :
    ∃ lam : ι → ℝ, ∃ mu : κ → ℝ,
      HasGradientAt (fun z => f z - ∑ i, lam i * c i z - ∑ j, mu j * g j z) 0 x ∧
      (∀ j, 0 ≤ mu j) ∧ ∀ j, mu j * g j x = 0 := by
  classical
  obtain ⟨lam,mu,heq,hmu,hcomp⟩ := linearized_multipliers hmin hd dc dg
    (fun j => g j x) hCQ
  have hd' := (hd.sub (HasGradientAt.sum (u:=Finset.univ)
    (fun i _ => (hc i).const_mul (lam i)))).sub
      (HasGradientAt.sum (u:=Finset.univ) (fun j _ => (hg j).const_mul (mu j)))
  have hz : df - ∑ i, lam i • dc i - ∑ j, mu j • dg j = 0 := by
    rw [heq]
    abel
  refine ⟨lam,mu,?_,hmu,hcomp⟩
  simpa [hz] using hd'
