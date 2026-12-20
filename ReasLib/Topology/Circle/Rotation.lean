/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Homotopy.Basic

/-!
# Rotations of the unit circle

Right multiplication by a fixed unit complex number `c` is homotopic to the
identity on the circle. A path from `c` to `1` supplies the multiplier at
each time of the homotopy.
-/

public section

open scoped ContinuousMap

namespace Circle

/-- Right multiplication by a fixed unit complex number is homotopic to the identity on the unit circle. -/
theorem mulRight_homotopic_id (c : Circle) :
    (ContinuousMap.mulRight c : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
  refine ⟨{
    toFun := fun x ↦ x.2 * (PathConnectedSpace.somePath c 1) x.1
    continuous_toFun := by
      -- The homotopy is the pointwise product of the identity-in-space and the chosen path in time.
      exact
        continuous_snd.mul
          ((PathConnectedSpace.somePath c 1).continuous.comp continuous_fst)
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    -- At time `0`, the path contributes the phase `c`.
    simp [ContinuousMap.mulRight]
  · intro z
    -- At time `1`, the path contributes the neutral element.
    simp

end Circle
