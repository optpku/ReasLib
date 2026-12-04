/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism

/-!
# Ringed crystalline interfaces for open subschemes

This module reexports the ringed crystalline morphism interface for work
with open subschemes over a prime-local divided-power base. The interface
includes ringed crystalline sites and the small Zariski site of a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime]

end AlgebraicGeometry.Scheme.Crystalline
