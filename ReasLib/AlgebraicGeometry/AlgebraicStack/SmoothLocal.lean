/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Fpqc
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.BaseChange
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective.Fpqc
import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Equivalence
import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Smooth-local transfer for algebraic stacks

A smooth-local property of schemes transfers between surjective smooth scheme
atlases, arbitrary smooth scheme maps, and the corresponding algebraic-space
tests of an algebraic stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace existsSurjectiveSmooth

end existsSurjectiveSmooth

namespace forallSmooth

end forallSmooth

namespace existsSurjectiveSmoothSpace

end existsSurjectiveSmoothSpace

namespace forallSmoothSpace

end forallSmoothSpace

namespace hasSmoothLocal

end hasSmoothLocal

end AlgebraicGeometry.AlgebraicStack
