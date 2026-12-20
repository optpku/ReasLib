/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Kaehler.BaseChange
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kähler differentials of quotient maps

This leaf owns the kernel-identified form of the conormal exact sequence for
a surjective map of commutative algebras.

@stack 00RU
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace KaehlerDifferential.Quotient

section Conormal

variable {R : Type u} {S : Type v} {S' : Type w}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S']

/-- The conormal map for a surjection, written using an explicitly chosen
ideal identified with the kernel. -/
@[stacks 00RU "kernel-identified conormal map"]
noncomputable def conormalToBaseChange
    (I : Ideal S) (hI : RingHom.ker (algebraMap S S') = I) :
    I.Cotangent →ₗ[S] S' ⊗[S] Ω[S⁄R] :=
  (KaehlerDifferential.kerCotangentToTensor R S S').comp
    (Ideal.Cotangent.equivOfEq I (RingHom.ker (algebraMap S S')) hI.symm).toLinearMap

/-- The conormal map for the canonical quotient `S → S ⧸ I`, promoted to a
linear map over the quotient ring. -/
@[stacks 00RU "quotient-linear conormal map"]
noncomputable def conormalToQuotient (I : Ideal S) :
    I.Cotangent →ₗ[S ⧸ I] (S ⧸ I) ⊗[S] Ω[S⁄R] :=
  (conormalToBaseChange (R := R) (S := S) (S' := S ⧸ I) I (Ideal.mk_ker (I := I))).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

variable [Algebra R S'] [IsScalarTower R S S']

end Conormal

section BaseChange

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

namespace BaseChange

/-- The algebra structure on `S ⧸ K` over `S ⧸ J` selected by an inclusion
`J ≤ K`.  It is a named value rather than a global instance because the inclusion
is a theorem argument. -/
@[reducible]
def factorAlgebra (J K : Ideal S) (hJK : J ≤ K) :
    Algebra (S ⧸ J) (S ⧸ K) :=
  RingHom.toAlgebra (Ideal.Quotient.factor hJK)

/-- The differential of `J` vanishes after base change to `S ⧸ K`.  Equivalently,
the differentials of generators of `J` lie in `K • Ω[S⁄R]`. -/
def differentialVanishesMod (J K : Ideal S) : Prop :=
  ∀ ⦃x : S⦄, x ∈ J →
    KaehlerDifferential.D R S x ∈ K • (⊤ : Submodule S Ω[S⁄R])

/-- The canonical comparison from Kähler differentials of `S` to those of
`S ⧸ J`, after both sides are base changed to `S ⧸ K`. -/
noncomputable def map (J K : Ideal S) (hJK : J ≤ K) :
    letI : Algebra (S ⧸ J) (S ⧸ K) := factorAlgebra J K hJK
    letI : IsScalarTower S (S ⧸ J) (S ⧸ K) :=
      IsScalarTower.of_algebraMap_eq
        (R := S) (S := S ⧸ J) (A := S ⧸ K) fun _ ↦ rfl
    (S ⧸ K) ⊗[S] Ω[S⁄R] →ₗ[S ⧸ K]
      (S ⧸ K) ⊗[S ⧸ J] Ω[(S ⧸ J)⁄R] :=
  -- Local instance justification (defeq pin): `factorAlgebra` is the unique quotient action
  -- determined by `J ≤ K`; it must remain local because `hJK` is theorem data.
  letI : Algebra (S ⧸ J) (S ⧸ K) := factorAlgebra J K hJK
  letI : IsScalarTower S (S ⧸ J) (S ⧸ K) :=
    IsScalarTower.of_algebraMap_eq
      (R := S) (S := S ⧸ J) (A := S ⧸ K) fun _ ↦ rfl
  KaehlerDifferential.tensorMapBaseChange R S (S ⧸ J) (S ⧸ K)

end BaseChange

end BaseChange

end KaehlerDifferential.Quotient
