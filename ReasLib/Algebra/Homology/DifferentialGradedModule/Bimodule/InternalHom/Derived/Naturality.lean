/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.QuasiIso
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Linear.Right

/-!
# Naturality of Derived Fixed-Source Internal Hom

The contravariant precomposition map on DG homotopy categories induces the canonical natural
transformation on total right-derived internal-Hom functors. No derived morphism is chosen from
an existence proof: the only input map is the explicit homotopy-level precomposition map.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory

namespace DifferentialGradedBimodule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end DifferentialGradedBimodule.InternalHom
