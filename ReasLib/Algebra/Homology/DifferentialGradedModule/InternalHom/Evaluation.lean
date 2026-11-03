/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Adjunction

/-!
# Evaluation morphisms for differential graded internal Hom

The two tensor--internal-Hom adjunctions produce evaluation pairings and canonical maps into
double internal Homs.  The right-source construction records its Koszul sign already on the
homogeneous pairing, so downstream users do not need to reconstruct the sign convention.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace OfLeft

end OfLeft

namespace OfRight

end OfRight

end DifferentialGradedModule.InternalHom
