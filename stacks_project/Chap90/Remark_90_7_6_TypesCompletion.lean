/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion

/-!
# Compatibility checks for set-valued completion

This module keeps the source-facing compatibility surface used by existing
chapter consumers while the mathematical declarations live in `ReasLib`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- The set-valued completion is a functor on complete local algebras. -/

/- Its object and map formulas are inverse-limit constructions. -/

/- The truncation tower and its induced morphisms are available to consumers. -/

/- The compatible-element reconstruction API is retained under its canonical owner. -/

