/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffinePlane

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.DoubledOrigin

variable (k : Type u) [Field k] (n : ℕ)

/- Example 26.14.3 (Affine space with zero doubled): the reusable owner supplies the concrete
glued scheme, its affine charts and fold, the global-sections comparison, and its key topological
consequences. -/

@[stacks 01JD "zero-section algebra map"] #check evalAtOriginAlgHom k n

@[stacks 01JD] #check PuncturedAffineSpace.coordinateModelIso
  (ULift.{u} (Fin n)) k

section PositiveDimension

variable (hn : 1 ≤ n)

end PositiveDimension

section DimensionGreaterThanOne

variable (hn' : 1 < n)

end DimensionGreaterThanOne

end AlgebraicGeometry.DoubledOrigin
