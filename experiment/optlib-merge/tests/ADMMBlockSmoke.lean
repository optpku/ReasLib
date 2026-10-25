import ReasLib
import «experiment».«optlib-merge».tests.ADMMBlockRecovery
section
open Set InnerProductSpace
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

-- Zero penalty and zero operator recover ordinary convex minimization without inner products on E.
example {f : E → ℝ} (hf : ConvexOn ℝ univ f) (ell : F →L[ℝ] ℝ) (x : E) :
    IsMinOn f univ x ↔ (0 : E →L[ℝ] ℝ) ∈ subdifferentialAt f x := by
  have h := isMinOn_augmentedLagrangian_iff_subgradient hf (0 : E →L[ℝ] F) (0 : F) ell (le_refl (0 : ℝ)) x
  have heq : augmentedLagrangian f (fun u => (0 : E →L[ℝ] F) u - (0 : F)) ell 0 = f := by
    funext u
    simp [augmentedLagrangian]
  rw [heq] at h
  simpa using h

-- Zero quadratic penalty keeps an arbitrary, possibly nonzero linear multiplier pullback.
example {f : E → ℝ} (hf : ConvexOn ℝ univ f) (A : E →L[ℝ] F) (b : F)
    (ell : F →L[ℝ] ℝ) (x : E) :
    IsMinOn (fun u => f u + ell (A u - b)) univ x ↔
      -(ell.comp A) ∈ subdifferentialAt f x := by
  have h := isMinOn_augmentedLagrangian_iff_subgradient hf A b ell (le_refl (0 : ℝ)) x
  have heq : augmentedLagrangian f (fun u => A u - b) ell 0 = (fun u => f u + ell (A u - b)) := by
    funext u
    simp [augmentedLagrangian]
  rw [heq] at h
  simpa using h

-- With A=0 the residual may be nonzero; it adds only a constant.
example {f : E → ℝ} (hf : ConvexOn ℝ univ f) (b : F) (ell : F →L[ℝ] ℝ)
    {rho : ℝ} (hrho : 0 ≤ rho) (x : E) :
    IsMinOn (augmentedLagrangian f (fun _ => -b) ell rho) univ x ↔
      (0 : E →L[ℝ] ℝ) ∈ subdifferentialAt f x := by
  simpa using isMinOn_augmentedLagrangian_iff_subgradient hf (0 : E →L[ℝ] F) b ell hrho x

-- The nonnegative penalty assumption matters for the reverse implication.
example : ¬ IsMinOn (augmentedLagrangian (fun _ : ℝ => 0) (fun x => x)
    (0 : ℝ →L[ℝ] ℝ) (-1)) univ 0 := by
  intro h
  have h1 : augmentedLagrangian (fun _ : ℝ => 0) (fun x => x) (0 : ℝ →L[ℝ] ℝ) (-1) 0 ≤
      augmentedLagrangian (fun _ : ℝ => 0) (fun x => x) (0 : ℝ →L[ℝ] ℝ) (-1) 1 := h (by trivial)
  norm_num [augmentedLagrangian] at h1
end

-- At the negative quadratic's critical point the dual support condition still holds.
example : -(((0 : ℝ →L[ℝ] ℝ) + (-1 : ℝ) • InnerProductSpace.toDualMap ℝ ℝ (0 : ℝ)).comp
    (ContinuousLinearMap.id ℝ ℝ)) ∈ subdifferentialAt (fun _ : ℝ => 0) 0 := by
  have h : IsMinOn (fun _ : ℝ => (0 : ℝ)) Set.univ 0 := by intro _ _; change (0 : ℝ) ≤ 0; exact le_rfl
  have hz := (zero_mem_subdifferentialWithinAt_iff (f := fun _ : ℝ => 0) (s := Set.univ) (x := 0)).mpr h
  rw [subdifferentialWithinAt_univ] at hz
  simpa using hz
