/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Length.ResidueImage

/-!
# Compatibility checks for residue-image length comparison

This source-facing module retains the previously exposed residue-image API while its
declarations are owned by `ReasLib.RingTheory.LocalRing.Length.ResidueImage`.
-/

@[expose] public section

open IsLocalRing

universe u v w

namespace Algebra

variable {Λ : Type u} {k : Type v} [CommRing Λ] [Field k] [Algebra Λ k]

#check (residueImage Λ k : Type u)

section Integral

variable [Algebra.IsIntegral Λ k]

#check (residueImage.instIsMaximal : (RingHom.ker (algebraMap Λ k)).IsMaximal)
#check (residueImage.instField : Field (residueImage Λ k))
#check (residueImage.instAlgebra : Algebra (residueImage Λ k) k)
#check (residueImage.instIsScalarTower : IsScalarTower Λ (residueImage Λ k) k)

end Integral

section Finite

variable [Module.Finite Λ k]

#check (residueImage.instFinite : Module.Finite (residueImage Λ k) k)
#check (Module.length_eq_finrank (residueImage Λ k) k :
  Module.length (residueImage Λ k) k = Module.finrank (residueImage Λ k) k)

end Finite

#check (residueImage.algEquivOfSurjective :
  Function.Surjective (algebraMap Λ k) → residueImage Λ k ≃ₐ[Λ] k)

section Local

variable [IsLocalRing Λ] [IsLocalHom (algebraMap Λ k)] [Algebra.IsIntegral Λ k]

#check (residueImage.equivResidueField : residueImage Λ k ≃ₐ[Λ] ResidueField Λ)

end Local

end Algebra

namespace IsLocalRing

open Algebra

end IsLocalRing
