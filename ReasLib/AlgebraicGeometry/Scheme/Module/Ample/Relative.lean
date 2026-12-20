/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative ampleness of scheme modules

This file owns relative ampleness for a module over a morphism of schemes.  It
builds on the absolute ampleness object property and the canonical tensor
product on scheme modules.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}

/-- Restrict a module to the preimage of an open subscheme of the base. -/
@[stacks 01VR "module restriction to a base-open preimage"]
abbrev restrictToBasePreimage
    (f : X ⟶ S) (L : X.Modules) (V : S.Opens) :
    (f ⁻¹ᵁ V).toScheme.Modules :=
  L.restrict ((f ⁻¹ᵁ V).ι)

end

end AlgebraicGeometry
