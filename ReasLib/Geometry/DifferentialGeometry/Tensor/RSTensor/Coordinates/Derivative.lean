/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.CoordinateBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A curve of covariant tensors is differentiable when all components
in a fixed finite basis have the indicated derivatives. -/
theorem tensor0S_hasDerivWithinAt_of_components {ι : Type*} [Finite ι] {r : ℕ} {x : M}
    (basis : Module.Basis ι 𝕜 (TangentSpace I x))
    {A : 𝕜 → Tensor0SSpace r I x} {A' : Tensor0SSpace r I x} {J : Set 𝕜} {t : 𝕜}
    (hA : ∀ slots, HasDerivWithinAt (fun s => component0S (I := I) basis (A s) slots)
      (component0S (I := I) basis A' slots) J t) : HasDerivWithinAt A A' J t := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : FiniteDimensional 𝕜 E := by
    change FiniteDimensional 𝕜 (TangentSpace I x)
    exact basis.finiteDimensional_of_finite
  have hsum : HasDerivWithinAt
      (fun s => ∑ slots, component0S (I := I) basis (A s) slots •
        tensor0SBasis (I := I) basis r slots)
      (∑ slots, component0S (I := I) basis A' slots • tensor0SBasis (I := I) basis r slots) J t :=
    HasDerivWithinAt.fun_sum fun slots _ =>
      (hA slots).smul_const (tensor0SBasis (I := I) basis r slots)
  simpa only [← tensor0SBasis_repr, Module.Basis.sum_repr] using hsum

/-- Differentiability can be checked componentwise in any finite basis. -/
theorem tensor0S_differentiableAt_of_components {ι : Type*} [Finite ι] {r : ℕ} {x : M}
    (basis : Module.Basis ι 𝕜 (TangentSpace I x))
    {A : 𝕜 → Tensor0SSpace r I x} {t : 𝕜}
    (hA : ∀ slots : Fin r → ι, DifferentiableAt 𝕜 (fun s => A s (fun i => basis (slots i))) t) :
    DifferentiableAt 𝕜 A t := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : FiniteDimensional 𝕜 E := by
    change FiniteDimensional 𝕜 (TangentSpace I x)
    exact basis.finiteDimensional_of_finite
  let c (slots : Fin r → ι) := deriv (fun s => A s (fun i => basis (slots i))) t
  let A' := (coordEquiv0S (I := I) basis r).symm c
  have h : HasDerivWithinAt A A' Set.univ t := by
    apply tensor0S_hasDerivWithinAt_of_components basis
    intro slots
    have hc : component0S (I := I) basis A' slots = c slots :=
      coordEquiv0S_symm_apply basis c slots
    rw [hc]
    exact (hA slots).hasDerivAt.hasDerivWithinAt
  exact (h.hasFDerivWithinAt.hasFDerivAt Filter.univ_mem).differentiableAt

end DifferentialGeometry.Tensor0SBundle
