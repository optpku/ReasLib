/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Fundamental algebraic cycles

This file defines the fundamental cycle of a locally Noetherian scheme and its decomposition
into generic-point components.
-/

@[expose] public section

open Function Set Topology TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The multiplicity of a generic point is the finite length of its local ring over itself. -/
noncomputable def genericMultiplicity (X : Scheme.{u}) [IsLocallyNoetherian X]
    (η : genericPoints X) : ℕ :=
  (Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat

end AlgebraicGeometry.AlgebraicCycle
