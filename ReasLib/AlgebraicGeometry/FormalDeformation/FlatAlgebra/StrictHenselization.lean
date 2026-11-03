/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.RingTheory.Henselian.StrictHenselization

/-!
# Strict henselization of flat algebra deformations
-/

@[expose] public section

open CategoryTheory Functor

universe u

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (P : Type u) [CommRing P] [Algebra k P]
variable (Psh : Type u) [CommRing Psh] [Algebra k Psh] [Algebra P Psh]

namespace IsStrictHenselizationFunctor

variable {Λ k P Psh}

end IsStrictHenselizationFunctor

end FlatAlgebraCat
