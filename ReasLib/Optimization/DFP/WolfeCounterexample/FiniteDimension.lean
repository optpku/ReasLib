/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.WolfeCounterexample.Planar
public import ReasLib.Optimization.DFP.WolfeCounterexample.Transport
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Weak Wolfe DFP counterexamples in finite dimension

In every Euclidean dimension at least two, there is a globally `C²` objective
whose Hessian lies between `(1 / 2)I` and `(3 / 2)I` and an inverse DFP run
whose gradient norms tend to a positive limit despite satisfying the weak Wolfe
conditions with coefficients `(1 / 4, 3 / 4)`. The construction extends the
planar example by an orthogonal quadratic factor and identifies the resulting
coordinates with `Fin n` by a linear isometry.
-/

public section

noncomputable section

namespace DFP

/-- A weak-Wolfe inverse-form DFP counterexample certificate on a finite
coordinate type, with Hessian bounds `(1 / 2)I` and `(3 / 2)I` and Wolfe
coefficients `(1 / 4, 3 / 4)`. -/
abbrev WeakWolfeCounterexample (ι : Type u) [Fintype ι] :=
  DFP.WolfeCounterexample ι (1 / 2) (3 / 2) (1 / 4) (3 / 4)

/-- For every `n` with
`2 ≤ n`, there is a globally `C²` objective on `EuclideanSpace ℝ (Fin n)` with
Hessian between `(1 / 2)I` and `(3 / 2)I`, and a positive-step inverse-form DFP
trajectory satisfying weak Wolfe with `(1 / 4, 3 / 4)` whose gradient norms tend to
a positive limit. -/
theorem existsWeakWolfeCounterexample (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (WeakWolfeCounterexample (Fin n)) := by
  classical
  obtain ⟨cPlanar⟩ := existsPlanarWeakWolfeCounterexample
  let m : ℕ := n - 2
  have hLowerIdentity : (1 / 2 : ℝ) ≤ 1 := by
    norm_num
  have hIdentityUpper : (1 : ℝ) ≤ 3 / 2 := by
    norm_num
  obtain ⟨cSum⟩ := DFP.WolfeCounterexample.orthogonalSum
    (κ := Fin m) cPlanar hLowerIdentity hIdentityUpper
  have hdimension : 2 + m = n := by
    dsimp only [m]
    omega
  let e : Fin n ≃ Fin 2 ⊕ Fin m :=
    (finCongr hdimension.symm).trans finSumFinEquiv.symm
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2 ⊕ Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hLowerNonnegative : (0 : ℝ) ≤ 1 / 2 := by
    norm_num
  have hUpperNonnegative : (0 : ℝ) ≤ 3 / 2 := by
    norm_num
  exact DFP.WolfeCounterexample.pullback_linearIsometryEquiv cSum Q
    hLowerNonnegative hUpperNonnegative

end DFP
