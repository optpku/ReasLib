/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZero
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.ResidueMap
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber

/-!
# Finite-dimensionality of residue derivations

Base-linear derivations from a Noetherian complete local algebra into its identified
residue field form a finite-dimensional vector space over that field.
-/

@[expose] public section

open CategoryTheory TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

noncomputable section

/-- A coefficient space has the scalar action of a complete local algebra through its residue map. -/
instance (priority := 80) instModule_carrier_of_residue (S : CompleteLocalAlgCat Λ k)
    (V : Type u) [AddCommGroup V] [Module k V] : Module S.carrier V :=
  Module.compHom V (residueFieldHom S).toRingHom

end

end CompleteLocalAlgCat
