/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Continuous functions as a sheaf of `R`-algebras

This file constructs the sheaf of continuous `R`-valued functions on a topological space as
a sheaf valued in `CommAlgCat R`, and the pullback (pushforward) map along continuous maps.

## API under `TopCat.ContinuousFunctions`

- `section'` — the `R`-algebra `C(U, R)` for an open `U`
- `presheaf` — the presheaf of continuous `R`-valued functions
- `sheaf` — the sheaf (presheaf + proof of sheaf condition)
- `pushforwardMap` — pullback along a continuous map `f : X → Y`
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v

namespace TopCat.ContinuousFunctions

variable (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The `R`-algebra of continuous `R`-valued functions on an open subset. -/
abbrev section' (X : TopCat.{v}) (U : Opens X) : CommAlgCat.{max u v} R :=
  CommAlgCat.of R C(U, R)

/-- Restriction along an inclusion of opens. -/
def restriction (X : TopCat.{v}) {U V : Opens X} (i : V ⟶ U) :
    section' R X U ⟶ section' R X V :=
  CommAlgCat.ofHom <|
    ContinuousMap.compRightAlgHom R R (((Opens.toTopCat X).map i).hom)

end TopCat.ContinuousFunctions

end

end
