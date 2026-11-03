/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.KFlat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Restriction.Ordinary
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KFlat
import StacksCheckRecall

@[expose] public section

noncomputable section

open DifferentialGradedModule.BaseChange

/- Lemma 22.33.8 (0BYZ) (1): for a K-flat cochain DGA `A` over `R`, relative derived
tensoring along `A ⟶ A ⊗[R] S` is the total right derived functor of `M ↦ M ⊗[R] S`. -/
section RightDerived

universe uR uS uA

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
variable (A : CochainDGAlgebra.{uR, uA} R) 

end RightDerived

/- Lemma 22.33.8 (0BYZ) (2): the ordinary restriction-of-scalars square for base change
commutes on derived categories. -/
section Square

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (A : CochainDGAlgebra.{u, u} R)

/- The underlying DGA-level square is the more general reusable companion. -/

end Square

/- Lemma 22.33.8 (0BYZ) (3): if `A` and the underlying `R`-complex of `M` are K-flat,
the ordinary tensor product represents relative derived tensor. -/
section Representation

universe uR uS uA

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
variable (A : CochainDGAlgebra.{uR, uA} R) 

/- The isomorphism wrapper exposes the same comparison for downstream `.hom`/`.inv` use. -/

end Representation

end
