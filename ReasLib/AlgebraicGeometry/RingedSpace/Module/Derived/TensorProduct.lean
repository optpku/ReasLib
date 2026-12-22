/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived tensor product on a ringed space

This is the ringed-space source-facing facade for the canonical fixed-right derived tensor owner.
The underlying data are `DerivedTensor.Right.functor` and its counit; no chosen representative or
chapter-local quotient lift is introduced here.
-/

open AlgebraicGeometry CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor

/-! Short names for the canonical fixed-right source layer.  The longer ringed-space names above
are retained as source-compatible bridges; new code can stay inside this namespace. -/

end AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor

namespace RingedTensor

/- Scoped source-facing notation for the ringed-space derived tensor object. -/
set_option quotPrecheck false in
scoped notation:70 K:70 " ⊗^L " L:71 =>
  (AlgebraicGeometry.RingedSpace.derivedTensorProduct L).obj K

end RingedTensor

end
