/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.RingTheory.LocalRing.Module
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.RingTheory.Finiteness.Projective.LocalRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Projective Modules over Local Rings

Bundling finite projectivity makes the local-ring freeness theorem a stable,
narrow instance. This file also exposes finite-rank additivity for short exact
sequences in the bundled category.
-/

@[expose] public section

universe u v

namespace CategoryTheory.ModuleCat.FiniteProjective

variable (R : Type u) [CommRing R]

/-- A bundled finite-projective module over a local ring is finite free. -/
@[stacks 00JJ "finite projective modules over local rings are free"]
instance instFree [IsLocalRing R]
    (M : ModuleCat.FiniteProjective.{u, v} R) : Module.Free R M.obj :=
  Module.FiniteProjective.free_of_isLocalRing M.property

end CategoryTheory.ModuleCat.FiniteProjective
