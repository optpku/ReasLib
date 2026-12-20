/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
import ReasLib.Geometry.DifferentialGeometry.Bundle.Section
import Mathlib.GroupTheory.Perm.Fin

/-! # Covariant derivatives preserve linear identities between slot permutations -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle TensorLieDeriv
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M] [T2Space M]
  {s : ℕ} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {A : Tensor0SField (I := I) (M := M) (n := ∞) s}
  {B : Tensor0SField (I := I) (M := M) (n := ∞) (s + 1)}
  {C : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2)}
  {ι : Type*} [Fintype ι]

/-- A constant linear relation among permutations of the slots of a tensor field
holds after differentiating, with the new derivative slot left fixed. -/
theorem TotalNabla0SRealizes.sum_permute_eq_zero
    (h : TotalNabla0SRealizes (I := I) s cov A B)
    (σ : ι → Equiv.Perm (Fin s)) (c : ι → ℝ)
    (hA : ∀ (p : M) (v : Fin s → TangentSpace I p), ∑ k, c k * A p (v ∘ σ k) = 0)
    (x : M) (u : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    ∑ k, c k * B x (Fin.cons u (slots ∘ σ k)) = 0 := by
  classical
  obtain ⟨X, hx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x u
  choose V hV using fun i => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots i)
  let v := fun i => V i x
  let w := fun i => cov (fun p => V i p) x (X x)
  let f := fun (k : ι) (p : M) => A p (fun i => V (σ k i) p)
  have hd (k : ι) : MDifferentiableAt I 𝓘(ℝ, ℝ) (f k) x :=
    (tensor0SField_eval_smooth_slots_contMDiffAt (I := I) A (V ∘ σ k) x).mdifferentiableAt
      (by simp)
  have hsum : ∑ k, c k * mvfderiv (I := I) (f k) x (X x) = 0 := by
    have hz : (fun p => ∑ k, c k * f k p) = fun _ : M => (0 : ℝ) :=
      funext fun p => hA p (fun i => V i p)
    have hdσ := mvfderiv_finset_sum_apply (I := I) Finset.univ
      (fun k p => c k * f k p) (X x) (fun k _ =>
        (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := c k) (x := x)).mul (hd k))
    rw [hz, mvfderiv_real_eq_mfderiv] at hdσ
    simp only [mfderiv_const, zero_apply, map_zero] at hdσ
    rw [hdσ]
    apply Finset.sum_congr rfl
    intro k _
    rw [mvfderiv_const_mul I _ (hd k)]
    rfl
  -- Reindex the correction terms by the original slot, independently of k.
  have he (k : ι) : B x (Fin.cons (X x) (v ∘ σ k)) =
      mvfderiv (I := I) (f k) x (X x) -
        ∑ i, A x (Function.update v i (w i) ∘ σ k) := by
    rw [← Equiv.sum_comp (σ k) (fun i => A x (Function.update v i (w i) ∘ σ k))]
    simp only [Function.update_comp_equiv, Equiv.symm_apply_apply]
    exact h.eval_smooth_slots X (V ∘ σ k) x
  rw [← hx, ← show v = slots from funext hV]
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hA]

/-- The same relation holds for the last slots of the Hessian, even before
the two derivative slots are contracted. -/
theorem TotalNabla0SRealizes.sum_permute_second_eq_zero
    (h : TotalNabla0SRealizes (I := I) s cov A B)
    (h' : TotalNabla0SRealizes (I := I) (s + 1) cov B C)
    (σ : ι → Equiv.Perm (Fin s)) (c : ι → ℝ)
    (hA : ∀ (p : M) (v : Fin s → TangentSpace I p), ∑ k, c k * A p (v ∘ σ k) = 0)
    (x : M) (u w : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    ∑ k, c k * C x (Fin.cons u (Fin.cons w (slots ∘ σ k))) = 0 := by
  let τ := fun k => Equiv.Perm.decomposeFin.symm (0, σ k)
  have hτ (k : ι) {p : M} (a : TangentSpace I p) (v : Fin s → TangentSpace I p) :
      Fin.cons a v ∘ τ k = Fin.cons a (v ∘ σ k) := by
    funext i
    cases i using Fin.cases <;> simp [τ]
  have hB (p : M) (v : Fin (s + 1) → TangentSpace I p) :
      ∑ k, c k * B p (v ∘ τ k) = 0 := by
    have hv : Fin.cons (v 0) (fun i : Fin s => v i.succ) = v := by
      funext i
      cases i using Fin.cases <;> simp
    rw [← hv]
    simp_rw [hτ]
    exact h.sum_permute_eq_zero σ c hA p _ _
  simpa only [hτ] using h'.sum_permute_eq_zero τ c hB x u (Fin.cons w slots)

end DifferentialGeometry.Tensor0SBundle
