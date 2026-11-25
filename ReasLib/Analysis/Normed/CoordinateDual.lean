module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators Matrix

@[expose] public section

/-- The continuous linear functional with coefficients `c` is the sum of the coordinate
projections scaled by `c`. -/
noncomputable def dotProductStrongDual {n : ℕ} (c : Fin n → ℝ) :
    StrongDual ℝ (Fin n → ℝ) :=
  ∑ i, c i • ContinuousLinearMap.proj i

/-- The continuous linear functional `dotProductStrongDual c` evaluates at `x` as `c ⬝ᵥ x`. -/
lemma dotProductStrongDual_apply {n : ℕ} (c x : Fin n → ℝ) :
    dotProductStrongDual c x = c ⬝ᵥ x := by
  simp [dotProductStrongDual, dotProduct]

/-- Every continuous linear functional on `Fin n → ℝ` is the dot product with a coefficient
vector, simultaneously at every input. -/
lemma strongDual_eq_dotProduct_fin {n : ℕ} (l : StrongDual ℝ (Fin n → ℝ)) :
    ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, l x = c ⬝ᵥ x := by
  let c : Fin n → ℝ := fun i ↦ l (Pi.single i 1)
  refine ⟨c, ?_⟩
  intro x
  have hx : x = ∑ i, x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  calc
    l x = l (∑ i, x i • Pi.single i 1) := congrArg l hx
    _ = ∑ i, l (x i • Pi.single i 1) := by rw [map_sum]
    _ = ∑ i, x i * l (Pi.single i 1) := by simp
    _ = ∑ i, l (Pi.single i 1) * x i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [mul_comm]
    _ = c ⬝ᵥ x := by
          simp [c, dotProduct]
