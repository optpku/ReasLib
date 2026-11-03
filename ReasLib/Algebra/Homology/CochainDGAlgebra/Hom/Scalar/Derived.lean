/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Scalar
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Coherence

/-!
# Derived Change of Scalars from the Base Ring

The canonical map from the base ring to a cochain differential graded algebra is compatible
with derived restriction and extension along every homomorphism of cochain DG algebras.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CochainDGAlgebra.Hom.Derived

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, u} R}

end CochainDGAlgebra.Hom.Derived
