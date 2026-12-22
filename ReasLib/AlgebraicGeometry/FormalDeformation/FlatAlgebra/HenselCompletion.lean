/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Henselian.Pair.Category
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion
public import ReasLib.RingTheory.Henselian.Pair.Completion
public import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Local henselization and completion of algebra deformations

Local henselization preserves the Artinian base. Completing along the
extended maximal ideal and transporting the residue ring gives the canonical
comparison with deformations of the completed local ring.
-/

@[expose] public section

open CategoryTheory Functor IsLocalRing RingPairCat
open scoped BasedFunctor

universe u

noncomputable section

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable [henselianPairInclusion.IsRightAdjoint]
variable (P : Type u) [CommRing P] [Algebra k P] [IsLocalRing P] [IsNoetherianRing P]

/-- The extended maximal ideal of a local ring in its henselization. -/
def henselExtendedMaximalIdealOf :
    Ideal (henselizationRing (pairOfIdeal (maximalIdeal P)) : Type u) :=
  Ideal.map (toHenselization (pairOfIdeal (maximalIdeal P))) (maximalIdeal P)

end FlatAlgebraCat

namespace FlatAlgebraCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

end FlatAlgebraCat

namespace FlatAlgebraCat

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable [henselianPairInclusion.IsRightAdjoint]

variable (P : Type u) [CommRing P] [IsLocalRing P] [IsNoetherianRing P]

/-- The completion of `P^h` along the extended maximal ideal. -/
abbrev henselCompleteRing (P : Type u) [CommRing P] [IsLocalRing P] : Type u :=
  AdicCompletion (henselExtendedMaximalIdealOf P)
    (henselizationRing (pairOfIdeal (maximalIdeal P)) : Type u)

end FlatAlgebraCat

end
