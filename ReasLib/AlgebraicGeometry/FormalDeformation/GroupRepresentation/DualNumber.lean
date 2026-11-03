/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Equiv.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms
public import ReasLib.AlgebraicGeometry.FormalDeformation.GroupRepresentation
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over

/-!
# Trivial dual-number lift of a group representation

The residue-fibre slice projection of `Def_{V, ρ0}` and the trivial `k[ε]`-lift of a
finite-dimensional representation `ρ0`.
-/

@[expose] public section

open CategoryTheory Functor
open scoped ChangeOfRings

noncomputable section

universe u

namespace GroupRepCat

variable (Γ Λ k : Type u) [Group Γ] [CommRing Λ] [IsNoetherianRing Λ] [Field k]
  [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [finiteV : Module.Finite k V]

end GroupRepCat
