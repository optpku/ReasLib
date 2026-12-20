/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Instances

/-!
# The residue-field object of the Artinian local algebra category
-/

@[expose] public section

open IsLocalRing

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- The residue field `k`, viewed as an object of `ArtinianLocalAlgCat Λ k`. -/
def residue : ArtinianLocalAlgCat Λ k :=
  of k ((Ideal.quotientEquivAlgOfEq Λ maximalIdeal_eq_bot).trans (AlgEquiv.quotientBot Λ k))

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The algebra map from an Artinian local algebra to its identified residue field. -/
noncomputable def toResidueHom (A : ArtinianLocalAlgCat Λ k) :
    A.carrier →ₐ[Λ] (residue Λ k).carrier :=
  A.residueFieldIso.toAlgHom.comp (Ideal.Quotient.mkₐ Λ (maximalIdeal A.carrier))

/-- The algebra structure on the identified residue field induced by the canonical residue map. -/
@[reducible] noncomputable def residueAlgebra (A : ArtinianLocalAlgCat Λ k) :
    Algebra A.carrier k :=
  (toResidueHom A).toRingHom.toAlgebra

/-- The identified residue field carries its canonical algebra structure over the local algebra. -/
noncomputable instance instAlgebraResidue (A : ArtinianLocalAlgCat Λ k) :
    Algebra A.carrier k :=
  residueAlgebra A

/-- The algebra map to the identified residue field is the canonical residue homomorphism. -/
theorem residueAlgebra_algebraMap (A : ArtinianLocalAlgCat Λ k) :
    algebraMap A.carrier k = (toResidueHom A).toRingHom := rfl

end ArtinianLocalAlgCat
