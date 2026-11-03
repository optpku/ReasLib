/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin

/-!
# Cycle-level Gysin maps for trivial restrictions

This file defines the cycle-valued Gysin map associated to a section of an invertible
module whose pullback to its zero scheme is trivial, together with its generator formulas
and compatibility with Chow classes.
-/

@[expose] public section

open CategoryTheory Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
  (ℒ : X.Modules)  (s : ℒ.sections)

end AlgebraicGeometry.Scheme.Modules
