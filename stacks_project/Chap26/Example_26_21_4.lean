/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.PuncturedAffineSpace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

section Field

variable (k : Type u) [Field k]

/- Example 26.21.4: glue two copies of countably generated affine space along the complement
of their origin. The resulting structure morphism is not quasi-separated. -/

@[stacks 01KL] #check PuncturedAffineSpace.coordinateModelIso (ULift.{u} ℕ) k

end Field

section Generalization

variable (k : Type u) [CommRing k] [Nontrivial k]

/- Over a general nontrivial base ring, the same construction doubles the zero section rather
than a single point and still gives a non-quasi-separated morphism. -/

end Generalization
