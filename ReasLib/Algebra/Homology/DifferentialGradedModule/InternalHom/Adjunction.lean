/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Relative tensor and internal-Hom adjunctions

This file packages internal Hom from an arbitrary bundled left or right differential graded
module.  It exposes concrete currying and uncurrying before forming the two adjunctions with the
relative tensor complex.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace OfLeft

/- The left-source counterpart of `OfRight.curry_apply` exposes the same
  pure-tensor computation without unfolding the cochain construction. -/

end OfLeft

namespace OfRight

end OfRight

end DifferentialGradedModule.InternalHom
