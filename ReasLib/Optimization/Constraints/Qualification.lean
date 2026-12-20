/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Analysis.Calculus.Implicit
public import ReasLib.Analysis.Calculus.Curve
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Constraint qualification and feasible curves

Suppose the equality gradients and the gradients of the active inequalities are
linearly independent at a feasible point. Under strict differentiability of these
constraints and continuity of the inactive inequalities at the point, every
linearized feasible direction is the initial derivative of a curve that is feasible
for sufficiently small positive times. The base point must lie in the interior of
the ambient domain.
-/

public section
noncomputable section
open Set Filter InnerProductSpace Topology

private lemma range_pi_inner_eq_top {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (v : ι → E) (hv : LinearIndependent ℝ v) :
    (ContinuousLinearMap.pi (fun i => toDualMap ℝ E (v i))).range = ⊤ := by
  let L : E →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun z w => inner ℝ z w
      map_add' := by intro a b; ext w; simp only [inner_add_left,Pi.add_apply]
      map_smul' := by intro a b; ext w; simp [inner_smul_left] }
  have hL : Function.Injective L := by
    intro a b hab
    apply (toDualMap ℝ E).injective
    ext w
    exact congrFun hab w
  have hli := hv.map' L (LinearMap.ker_eq_bot.mpr hL)
  have hs := (span_flip_eq_top_iff_linearIndependent (f:=fun i w => inner ℝ (v i) w)).mpr hli
  apply top_unique
  rw [←hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact ⟨w,rfl⟩

/- ReasLib/Optimization/Constraints/Qualification.lean: linear independence of active constraint gradients realizes every linearized feasible direction -/
/-- Strictly differentiable independent active constraints realize every
linearized feasible direction by a differentiable curve of feasible points.
The ambient domain need only be a neighborhood of the base point. -/
theorem exists_feasible_curve_of_linearIndependent
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] [Fintype κ]
    (D : Set E) (c : ι → E → ℝ) (g : κ → E → ℝ) (x : E)
    (dc : ι → E) (dg : κ → E)
    (hx : x ∈ interior D) (hc0 : ∀ i, c i x = 0) (hg0 : ∀ j, 0 ≤ g j x)
    (hc : ∀ i, HasStrictFDerivAt (c i) (toDualMap ℝ E (dc i)) x)
    (hg : ∀ j, g j x = 0 → HasStrictFDerivAt (g j) (toDualMap ℝ E (dg j)) x)
    (hcont : ∀ j, g j x ≠ 0 → ContinuousAt (g j) x)
    (hLI : LinearIndependent ℝ (Sum.elim dc (fun j : {j // g j x = 0} => dg j)))
    (v : E) (hvc : ∀ i, inner ℝ (dc i) v = 0)
    (hvg : ∀ j, g j x = 0 → 0 ≤ inner ℝ (dg j) v) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        γ t ∈ {z | z ∈ D ∧ (∀ i, c i z = 0) ∧ ∀ j, 0 ≤ g j z} := by
  classical
  let I := ι ⊕ {j // g j x = 0}
  let C : E → I → ℝ := fun z => Sum.elim (fun i => c i z) (fun j => g j z)
  let gradients : I → E := Sum.elim dc (fun j => dg j)
  let A := ContinuousLinearMap.pi (fun i => toDualMap ℝ E (gradients i))
  have hC : HasStrictFDerivAt C A x := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    cases i with
    | inl i => exact hc i
    | inr j => exact hg j j.property
  have hA : A.range = ⊤ := range_pi_inner_eq_top gradients hLI
  have hC0 : C x = 0 := by
    ext i
    cases i with
    | inl i => exact hc0 i
    | inr j => exact j.property
  obtain ⟨γ,hγ0,hγ,hlift⟩ := hC.exists_curve_lift hA v
  have hlim : Tendsto γ (𝓝 0) (𝓝 x) := by simpa only [hγ0] using hγ.continuousAt.tendsto
  have hD : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ D :=
    hlim.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hinactive : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, g j x ≠ 0 → 0 < g j (γ t) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : g j x = 0
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hj))
    · have hp : 0 < g j x := lt_of_le_of_ne (hg0 j) (Ne.symm hj)
      have ht : Tendsto (fun t => g j (γ t)) (𝓝 0) (𝓝 (g j x)) :=
        (hcont j hj).tendsto.comp hlim
      exact (ht.eventually (Ioi_mem_nhds hp)).mono (fun _ ht _ => ht)
  refine ⟨γ,hγ0,hγ,?_⟩
  filter_upwards [hD.filter_mono nhdsWithin_le_nhds,
    hlift.filter_mono nhdsWithin_le_nhds,
    hinactive.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htD htLift htInactive htpos
  rw [hC0,zero_add] at htLift
  refine ⟨htD,?_,?_⟩
  · intro i
    have h := congrFun htLift (Sum.inl i)
    simpa only [C,A,Pi.smul_apply,ContinuousLinearMap.pi_apply,
      toDualMap_apply_apply,gradients,Sum.elim_inl,hvc,mul_zero,smul_zero] using h
  · intro j
    by_cases hj : g j x = 0
    · have h := congrFun htLift (Sum.inr ⟨j,hj⟩)
      have heq : g j (γ t) = t * inner ℝ (dg j) v := by
        simpa only [C,A,Pi.smul_apply,ContinuousLinearMap.pi_apply,
          toDualMap_apply_apply,gradients,Sum.elim_inr] using! h
      rw [heq]
      exact mul_nonneg (le_of_lt htpos) (hvg j hj)
    · exact (htInactive j hj).le

