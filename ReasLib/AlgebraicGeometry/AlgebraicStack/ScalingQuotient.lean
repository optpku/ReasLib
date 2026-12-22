/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Defs.Filter
public import ReasLib.AlgebraicGeometry.AffineSpace.Scaling
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension

/-!
# Distinguished points for the scaling quotient of the affine line

For a field `k`, this module defines two scheme points of the affine line over `k`.
The origin is fixed by the multiplicative group's scaling action, and the point with
coordinate one represents the orbit of nonzero points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.AlgebraicStack.AffineLineQuotient

open AffineSpace GroupoidAlgebraicSpace GroupoidScheme

/-- The origin of the affine line over `k`, as a scheme point. -/
def origin (k : Type u) [Field k] : Scheme.affineSpaceOfRing 1 k :=
  homOfVector (𝟙 (Spec (.of k))) (fun _ ↦ 0) (default : Spec (.of k))

/-- The unit section of the affine line over `k`, as a scheme point. -/
def unitSection (k : Type u) [Field k] : Scheme.affineSpaceOfRing 1 k :=
  homOfVector (𝟙 (Spec (.of k))) (fun _ ↦ 1) (default : Spec (.of k))

end AlgebraicGeometry.AlgebraicStack.AffineLineQuotient

