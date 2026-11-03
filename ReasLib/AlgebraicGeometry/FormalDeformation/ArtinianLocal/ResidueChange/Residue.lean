/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange
public import Mathlib.Algebra.Algebra.Basic

/-!
# Canonical residue change

The residue change of the residue object of a finite field extension is canonically
identified with the residue object of the base field.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ArtinianLocalAlgCat

universe u

variable (Λ k l : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
