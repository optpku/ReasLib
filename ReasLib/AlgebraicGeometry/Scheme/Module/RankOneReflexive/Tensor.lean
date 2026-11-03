/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of rank-one reflexive modules

Reflexive tensor products induce a group law on isomorphism classes of rank-one reflexive coherent
modules on an integral locally Noetherian normal scheme.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

variable {X}

namespace RankOneReflexiveModule

end RankOneReflexiveModule

namespace RankOneReflexiveIsoClass

end RankOneReflexiveIsoClass

end AlgebraicGeometry.Scheme.Modules
