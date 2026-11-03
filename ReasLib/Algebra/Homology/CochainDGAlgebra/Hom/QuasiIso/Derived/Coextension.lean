/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso.Derived
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Scalar.Derived

/-!
# Derived Coextension along Quasi-isomorphisms of Cochain DG Algebras

Derived coextension from the base ring is compatible with derived extension of scalars along
a quasi-isomorphism of cochain differential graded algebras.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedBimodule

universe u

namespace CochainDGAlgebra.Hom.Derived

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, u} R}

end CochainDGAlgebra.Hom.Derived
