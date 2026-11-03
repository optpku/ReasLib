/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Category
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of restriction of scalars for chain DGAs

Restriction of scalars acts on chain-DGA morphisms and is canonically compatible with composition
of coefficient-ring homomorphisms.  The comparison is inherited degreewise from
`ModuleCat.restrictScalarsComp'App`; both directions therefore act as the identity on homogeneous
elements.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uS uT uU uB

namespace ChainDGAlgebra.RestrictScalars

private theorem hom_ext_of_toChainMap {R : Type uR} [CommRing R]
    {A B : ChainDGAlgebra.{uR, uB} R} {phi psi : ChainDGAlgebra.Hom A B}
    (h : phi.toChainMap = psi.toChainMap) : phi = psi := by
  cases phi
  cases psi
  cases h
  rfl

section Map

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable {B C D : ChainDGAlgebra.{uS, uB} S}

end Map

section Composition

variable {R : Type uR} {S : Type uS} {T : Type uT}
  [CommRing R] [CommRing S] [CommRing T]

end Composition

section Coherence

variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]

end Coherence

end ChainDGAlgebra.RestrictScalars
