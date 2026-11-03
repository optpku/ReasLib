/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Finiteness
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Constant
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Degreewise
public import ReasLib.AlgebraicTopology.SimplicialSet.Dimension
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
@stack 017L

# Finite simplicial sets and internal mapping objects

Degreewise finiteness, the required simplicial copowers, and an eventual dimension bound give the
finite-limit representability criterion for simplicial internal mapping objects. A vertex and
binary coproducts are one convenient way to construct those copowers, not part of the core
criterion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom

variable {C : Type uC} [Category.{vC} C]
variable [HasFiniteLimits C]
variable (U : SSet.{uS}) [U.ObjFinite] [HasCopowers U C]
variable (T : SimplicialObject C)

namespace presheaf

end presheaf

end CategoryTheory.SimplicialObject.internalHom

namespace CategoryTheory.SimplicialObject.HasInternalHoms

variable {C : Type uC} [Category.{vC} C] [HasFiniteLimits C]

end CategoryTheory.SimplicialObject.HasInternalHoms
