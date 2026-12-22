/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
public import ReasLib.Analysis.Convex.Bifunction.Orientation
public import ReasLib.Topology.Semicontinuity.BallEnvelope
public import ReasLib.Analysis.Convex.FunctionClosure

import Mathlib.Tactic.FinCases

/-!
# Convexity and closedness of bifunction graphs

Packing the parameter and decision coordinates together represents a bifunction
as a single extended-real-valued graph function. The module defines closed
convexity and Jensen convexity in this representation. A closed convex
bifunction with no bottom values has a Jensen-convex graph function that
agrees with its lower ball envelope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

@[expose] public section

/-- A convex bifunction is closed when its graph function is closed convex on `ℝ^(m + n)`. -/
def ClosedConvexBifunction {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConvexBifunction F ∧ ERealFunction.ClosedConvexFunction (bifunctionGraphFunction F)

namespace Bifunction

/-- Jensen convexity of the graph on the concatenated coordinate space. -/
def IsGraphConvex {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ERealFunction.IsJensenConvexOn Set.univ (bifunctionGraphFunction F)

/-- A closed convex graph with no bottom values is Jensen convex and agrees with its
lower ball envelope. -/
theorem graphConvex_and_rawClosed_of_closedConvex
    {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F) (hNoBot : ∀ u x, F u x ≠ ⊥) :
    IsGraphConvex F ∧ bifunctionGraphFunction F =
      ERealFunction.ballInfEnvelope (bifunctionGraphFunction F) := by
  refine ⟨?_, (ERealFunction.ballInfEnvelope_eq_self_of_lowerSemicontinuous hClosed.2.2).symm⟩
  have hGraphNeBot (z : Fin (m + n) → ℝ) : bifunctionGraphFunction F z ≠ ⊥ :=
    hNoBot (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j))
  have hJensen :=
    (convexFunctionOn_univ_iff_jensen_inequality _ hGraphNeBot).mp hClosed.1
  intro x y _ _ a b ha hb hab _
  let w : Fin 2 → ℝ := fun i => if i = 0 then a else b
  let z : Fin 2 → Fin (m + n) → ℝ := fun i => if i = 0 then x else y
  have hw (i : Fin 2) : 0 ≤ w i := by
    fin_cases i <;> simp [w, ha, hb]
  have hsum : Finset.univ.sum w = 1 := by
    simp [w, hab, Fin.sum_univ_two]
  simpa [w, z, Fin.sum_univ_two] using hJensen 2 w z hw hsum

end Bifunction
