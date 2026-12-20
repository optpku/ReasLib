/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PosDef.Sylvester
public import ReasLib.Topology.Compactness.Positivity
public import Mathlib.Topology.Instances.Matrix

/-!
# Uniform continuation of positive definiteness

For a jointly continuous family of complex Hermitian two-by-two matrices,
consider the first diagonal entry and determinant after subtracting a fixed
real scalar multiple of the identity. If their real parts are positive at
`L` for every point of a compact parameter set, compactness gives a common
closed interval to the right of `L` on which both inequalities persist. By
Sylvester's criterion, the shifted matrices are positive definite throughout
that interval.
-/

public section

open scoped ComplexOrder Topology

/-- For a jointly continuous Hermitian two-by-two matrix family, strict positivity
of the first diagonal entry and determinant after a fixed real scalar shift
at `L` persists uniformly over a compact set. The shifted matrices are positive
definite on a common closed right interval ending strictly before `U`. -/
theorem IsCompact.exists_shifted_posDef_on_Icc {X : Type} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (H : ℝ × X → Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Continuous H) (κ L U : ℝ) (hLU : L < U)
    (hHermitian : ∀ p : ℝ × X, (H p).IsHermitian)
    (hfirst : ∀ x ∈ K, 0 < ((H (L, x) -
      (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re)
    (hdet : ∀ x ∈ K, 0 < (H (L, x) -
      (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    ∃ δ : ℝ, 0 < δ ∧ L + δ < U ∧ ∀ γ ∈ Set.Icc L (L + δ), ∀ x ∈ K,
      (H (γ, x) - (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  let M := fun p : ℝ × X ↦ H p - (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hM : Continuous M := hH.sub continuous_const
  let f := fun p : ℝ × X ↦ min (M p 0 0).re (M p).det.re
  have hf : Continuous f :=
    (Complex.continuous_re.comp (hM.matrix_elem 0 0)).min
      (Complex.continuous_re.comp hM.matrix_det)
  have hpos : ∀ x ∈ K, 0 < f (L, x) := by
    intro x hx
    exact lt_min (hfirst x hx) (hdet x hx)
  obtain ⟨δ, hδ, hδU, he⟩ := IsCompact.exists_pos_forall_pos_on_Icc K hK f hf L U hLU hpos
  refine ⟨δ, hδ, hδU, ?_⟩
  intro γ hγ x hx
  have hm := lt_min_iff.mp (he γ hγ x hx)
  apply Matrix.IsHermitian.posDef_of_sylvester_fin_two ?_ hm.1 hm.2
  apply (hHermitian (γ, x)).sub
  apply Matrix.isHermitian_one.smul
  simp [isSelfAdjoint_iff]
