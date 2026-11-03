/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.MinimalVersal
import StacksCheckRecall

/-!
# Versal formal objects satisfying 90.15.0.2

A versal formal object of a predeformation category whose differential is
bijective on `Derivation Λ k k`-orbits is minimal versal, hence unique up to
isomorphism.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

/- Lemma 90.15.1 (1): if `p` is a predeformation category and `ξ` is a versal
formal object of `p` such that `BijectiveDifferentialOnOrbits ξ` holds, then `ξ`
is a minimal versal formal object. -/

/- Lemma 90.15.1 (2): if `p` is a predeformation category, then any two versal
formal objects of `p` satisfying `BijectiveDifferentialOnOrbits` are isomorphic. -/

