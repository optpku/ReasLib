/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.Matrix
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Matrix calculus for smooth functions on manifolds -/

public section

open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {s : Set M} {k : ℕ∞ω}
  {n : Type*} [Fintype n] [DecidableEq n] {A : M → Matrix n n 𝕜}

omit [DecidableEq n] in
/-- Smoothness of a matrix-valued map can be checked entrywise. -/
theorem contMDiffOn_iff :
    ContMDiffOn I 𝓘(𝕜, n → n → 𝕜) k (fun x i j => A x i j) s ↔
      ∀ i j, ContMDiffOn I 𝓘(𝕜) k (fun x => A x i j) s := by
  rw [contMDiffOn_pi_module_iff]
  exact forall_congr' fun _ => contMDiffOn_pi_module_iff

/-- The determinant of a smooth family of matrices is smooth even at singular fibres. -/
theorem contMDiffOn_det (h : ∀ i j, ContMDiffOn I 𝓘(𝕜) k (fun x => A x i j) s) :
    ContMDiffOn I 𝓘(𝕜) k (fun x => (A x).det) s :=
  fun x hx => (contDiff_det (n := k)).comp_contMDiffWithinAt (f := A)
    ((contMDiffOn_iff (A := A)).mpr h x hx)

/-- Entries of the adjugate of a smooth family are smooth everywhere. -/
theorem contMDiffOn_adjugate_entry (h : ∀ i j, ContMDiffOn I 𝓘(𝕜) k (fun x => A x i j) s)
    (i j : n) : ContMDiffOn I 𝓘(𝕜) k (fun x => (A x).adjugate i j) s :=
  (contMDiffOn_iff (A := fun x => (A x).adjugate)).mp
    (fun x hx => contDiff_adjugate.comp_contMDiffWithinAt (f := A)
      ((contMDiffOn_iff (A := A)).mpr h x hx)) i j

/-- The family only needs to be invertible on the prescribed set. -/
theorem contMDiffOn_inv_entry (h : ∀ i j, ContMDiffOn I 𝓘(𝕜) k (fun x => A x i j) s)
    (hu : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) :
    ContMDiffOn I 𝓘(𝕜) k (fun x => (A x)⁻¹ i j) s := by
  refine (contMDiffOn_iff (A := fun x => (A x)⁻¹)).mp ?_ i j
  exact fun x hx => (contDiffAt_inv_of_det_ne_zero (hu x hx)).comp_contMDiffWithinAt (f := A)
    ((contMDiffOn_iff (A := A)).mpr h x hx)

end Matrix
