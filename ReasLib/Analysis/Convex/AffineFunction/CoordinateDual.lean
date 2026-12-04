module

public import ReasLib.Analysis.Convex.AffineFunction
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

/-- A real-valued linear functional on coordinate space, coerced to `EReal`, is proper convex
on the whole space. -/
public lemma LinearMap.properConvexFunctionOn_coe
    {m : Nat} (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ))
      (fun u : Fin m → ℝ => ((uStar u : ℝ) : EReal)) := by
  let v := (dotProductEquiv ℝ (Fin m)).symm uStar
  have hpair (u : Fin m → ℝ) : u ⬝ᵥ v = uStar u := by
    rw [dotProduct_comm, ← dotProductEquiv_apply_apply]
    exact congrArg (fun f : Module.Dual ℝ (Fin m → ℝ) => f u)
      ((dotProductEquiv ℝ (Fin m)).apply_symm_apply uStar)
  simpa only [add_zero, hpair] using properConvexFunctionOn_affine_dotProduct v 0
