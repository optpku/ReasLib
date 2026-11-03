/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Reflexive
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion.Affine
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reflexive and torsion-free module sheaves

This file relates reflexivity, torsion-freeness, and the canonical morphism to the double dual
for coherent module sheaves on integral locally Noetherian schemes.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

namespace IsReflexive

end IsReflexive

end AlgebraicGeometry.Scheme.Modules
