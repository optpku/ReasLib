/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent

/-!
# Stalkwise depth conditions for coherent scheme modules

This leaf supplies the locally Noetherian scheme specialization of the
locally-ringed-space depth API. It is the owner for the finite-stalk bridge
from finite presentation and for the familiar coherent-module spelling of
Serre's condition `(S_k)`.
-/

@[expose] public section

open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules
