module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

public section

open scoped ContinuousMap

namespace ContinuousMap.Homotopic

/-- Pointwise multiplication of continuous maps into a space with continuous multiplication
preserves homotopy in both factors. -/
theorem mul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Mul Y] [ContinuousMul Y]
    {f₀ f₁ g₀ g₁ : C(X, Y)} (hf : f₀.Homotopic f₁) (hg : g₀.Homotopic g₁) :
    (f₀ * g₀).Homotopic (f₁ * g₁) := by
  rcases hf with ⟨F⟩
  rcases hg with ⟨G⟩
  exact ⟨{
    toFun := fun x ↦ F x * G x
    continuous_toFun := (map_continuous F).mul (map_continuous G)
    map_zero_left := fun x ↦ by rw [F.apply_zero, G.apply_zero, ContinuousMap.mul_apply]
    map_one_left := fun x ↦ by rw [F.apply_one, G.apply_one, ContinuousMap.mul_apply] }⟩

end ContinuousMap.Homotopic
