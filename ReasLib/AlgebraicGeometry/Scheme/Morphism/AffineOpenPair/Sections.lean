/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PresheafedSpace.Sections.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineOpenPair
import Mathlib.Tactic.CrossRefAttribute

/-!
# Section comparisons over a common affine target

This file combines the explicit common-target data for a pair of affine opens with the generic
presheafed-space pushout comparison. The comparison itself remains owned by the generic sections
library; this leaf only packages its scheme-specific inputs.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.CommonAffineTarget

variable {X S : Scheme.{u}} {f : X ⟶ S} {U V : X.affineOpens}

end AlgebraicGeometry.Scheme.Hom.CommonAffineTarget
