/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Node.CoordinateRing
public import ReasLib.Algebra.Module.EulerPoincare
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Prod
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Euler-Poincaré functions on the node

Evaluation on the two axis quotient modules classifies Euler-Poincaré functions on
finite modules over `k[x, y] / (xy)` when `k` is algebraically closed.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory.ModuleCat

namespace NodeCoordinateRing

/-- The finite-module Grothendieck class of the quotient cutting out one axis of the node. -/
def axisClass (k : Type u) [CommRing k] (i : Fin 2) :
    K0.finite.{u, u} (Ring k) :=
  K0.finiteClass (Ring k) (Ring k ⧸ axisIdeal k i)

/-- The additive evaluation map on the two axis classes, ordered as the quotient by
`(y)` followed by the quotient by `(x)`. -/
def evalAxisPair (k : Type u) [CommRing k] :
    Module.EulerPoincareFunction.{u, u} (Ring k) →+ ℤ × ℤ :=
  (AddMonoidHom.eval (axisClass k (1 : Fin 2))).prod
    (AddMonoidHom.eval (axisClass k (0 : Fin 2)))

end NodeCoordinateRing
