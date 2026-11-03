/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealQuotient
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback.Kernel
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient.Factorization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through an ideal quotient

Kernel containment, equivalently vanishing of the pulled-back ideal, characterizes the unique
factorization through an ideal quotient. The sheaf map and locally ringed-space morphism are
explicit data obtained from the generic ideal-sheaf quotient eliminator and the supported-quotient
lift; the factorization and uniqueness laws remain separate proof obligations.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.IdealQuotient

variable {X Y : LocallyRingedSpace.{u}}

end AlgebraicGeometry.LocallyRingedSpace.IdealQuotient
