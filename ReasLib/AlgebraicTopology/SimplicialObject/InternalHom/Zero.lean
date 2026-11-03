/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Constant.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero terms of simplicial internal-hom representations

An explicit representation of the global internal-hom presheaf restricts along constant objects
to a presheaf represented by its degree-zero term.  This statement is independent of skeletons;
the chosen `internalHom` is only a specialization of the explicit `RepresentableBy` API.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.internalHom.zero

variable {C : Type u} [Category.{v} C]
variable (U : SSet.{w}) (V : SimplicialObject C)
variable [HasCopowers U C]
variable {M : SimplicialObject C}

end CategoryTheory.SimplicialObject.internalHom.zero
