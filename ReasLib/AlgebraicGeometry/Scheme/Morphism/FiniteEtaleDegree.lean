/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Finite étale morphisms of degree prime to a natural number

`IsConstantDegreePrimeTo f ℓ` expresses that the scheme morphism `f` is finite locally
free of a single rank `d` over the target, with `d` coprime to `ℓ`. For a finite étale
morphism, that rank is its degree.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X S : Scheme.{u}}

/-- A finite étale morphism `f : X ⟶ S` has constant degree prime to `ℓ` if it
is finite locally free of some rank `d` with `Nat.Coprime d ℓ`. -/
def IsConstantDegreePrimeTo (f : X ⟶ S) (ℓ : ℕ) : Prop :=
  ∃ d : ℕ, Nat.Coprime d ℓ ∧ IsFiniteLocallyFreeOfRank f d

end AlgebraicGeometry.Scheme.FiniteEtale

end
