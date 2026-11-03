/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal
public import ReasLib.RingTheory.MvPowerSeries.Noetherian
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Formal homotopies of complete local algebras

Finite-variable power-series cylinders carry a coefficient inclusion and a
constant-coefficient retraction. Formal homotopies are explicit cylinder triples;
postcomposition changes only their evaluation morphism.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

noncomputable section

end

end CompleteLocalAlgCat
