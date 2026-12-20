/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Congruence for restriction of scalars on chain DGAs

Equal coefficient-ring homomorphisms induce canonically isomorphic restrictions of scalars.
The comparison is inherited degreewise from `ModuleCat.restrictScalarsCongr`, so both directions
act as the identity on every homogeneous element.  The objectwise comparisons assemble into a
natural isomorphism between the corresponding chain-DGA restriction functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uS uB

namespace ChainDGAlgebra.RestrictScalars

section Congruence

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable {f g k : R →+* S}

private theorem hom_ext_of_toChainMap {R : Type uR} [CommRing R]
    {A B : ChainDGAlgebra.{uR, uB} R} {phi psi : ChainDGAlgebra.Hom A B}
    (h : phi.toChainMap = psi.toChainMap) : phi = psi := by
  cases phi
  cases psi
  cases h
  rfl

end Congruence

end ChainDGAlgebra.RestrictScalars
