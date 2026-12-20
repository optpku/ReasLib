/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pairs of affine opens over a common affine target
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- Explicit data exhibiting two affine opens of `X` inside the inverse image of one affine
open of `S`. -/
@[stacks 01KO "common affine target data"]
structure Scheme.Hom.CommonAffineTarget
    (f : X ⟶ S) (U V : X.affineOpens) where
  /-- The chosen affine open in the target. -/
  target : S.affineOpens
  /-- The first affine open maps into the chosen target open. -/
  left_le : U ≤ f ⁻¹ᵁ target
  /-- The second affine open maps into the chosen target open. -/
  right_le : V ≤ f ⁻¹ᵁ target

/-- Package a chosen affine target and the two containment proofs as common-affine-target
data. -/
def Scheme.Hom.CommonAffineTarget.ofTarget
    {f : X ⟶ S} {U V : X.affineOpens}
    (W : S.affineOpens) (hU : U ≤ f ⁻¹ᵁ W) (hV : V ≤ f ⁻¹ᵁ W) :
    f.CommonAffineTarget U V where
  target := W
  left_le := hU
  right_le := hV

/-- Two affine opens of `X` have a common affine target under `f` when both map into one affine
open of `S`. -/
@[stacks 01KO "existence of a common affine target"]
def Scheme.Hom.HasCommonAffineTarget
    (f : X ⟶ S) (U V : X.affineOpens) : Prop :=
  ∃ W : S.affineOpens, U ≤ f ⁻¹ᵁ W ∧ V ≤ f ⁻¹ᵁ W

namespace Scheme.Hom.CommonAffineTarget

variable {f : X ⟶ S} {U V : X.affineOpens}

/-- Exchange the two source opens while retaining the same affine target. -/
@[stacks 01KO "swap common affine target data"]
def swap (W : f.CommonAffineTarget U V) : f.CommonAffineTarget V U where
  target := W.target
  left_le := W.right_le
  right_le := W.left_le

end Scheme.Hom.CommonAffineTarget

end AlgebraicGeometry
