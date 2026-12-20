/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Quotient
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Cotangent

/-!
# Infinitesimal quotients of Artinian local algebras

Residue-identified Artinian local algebras have canonical quotients by the square
of the maximal ideal and by the relative infinitesimal denominator. Morphisms
induce residue-compatible local algebra maps on these quotients.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- The quotient of an Artinian local algebra by the square of its maximal ideal. -/
noncomputable def modSquare (A : ArtinianLocalAlgCat Λ k) : ArtinianLocalAlgCat Λ k :=
  A.quotient (maximalIdeal A.carrier ^ 2) (Ideal.pow_le_self two_ne_zero)

/-- The carrier of the square quotient is the ring quotient by the maximal-ideal square. -/
theorem modSquare_carrier (A : ArtinianLocalAlgCat Λ k) :
    (modSquare A).carrier = (A.carrier ⧸ maximalIdeal A.carrier ^ 2) := rfl

/-- The square quotient is the categorical quotient by the maximal-ideal square. -/
theorem modSquare_spec (A : ArtinianLocalAlgCat Λ k) :
    modSquare A = A.quotient (maximalIdeal A.carrier ^ 2) (Ideal.pow_le_self two_ne_zero) :=
  rfl

end ArtinianLocalAlgCat
