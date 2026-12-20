/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue

/-!
# Residue-field change for Artinian local algebras
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

namespace ArtinianLocalAlgCat

section ResidueChange

variable {Λ l : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field l] [Algebra Λ l]
  [Module.Finite Λ l]
variable (k : Type u) [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable (B : ArtinianLocalAlgCat Λ l)

/-- The structure map `k → l` is local. -/
instance instIsLocalHom_toAlgHom :
    IsLocalHom (IsScalarTower.toAlgHom Λ k l) := by
  let h : IsLocalHom (IsScalarTower.toAlgHom Λ k l).toRingHom := inferInstance
  exact ⟨fun x hx => h.map_nonunit x hx⟩

end ResidueChange

section ResidueChangeMap

variable {Λ l : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field l] [Algebra Λ l]
  [Module.Finite Λ l]
variable (k : Type u) [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]

end ResidueChangeMap

section ResidueChangeFunctor

variable (Λ k l : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]

end ResidueChangeFunctor

end ArtinianLocalAlgCat
