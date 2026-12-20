/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AffineFunction
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Proper convexity of coordinate linear functionals

`LinearMap.properConvexFunctionOn_coe` shows that every real linear functional on
`Fin m → ℝ` is proper convex on the whole space when viewed as an `EReal`-valued
function. The dot product represents the functional by a coordinate vector, so
this is the case of an affine dot product with zero constant term.
-/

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
