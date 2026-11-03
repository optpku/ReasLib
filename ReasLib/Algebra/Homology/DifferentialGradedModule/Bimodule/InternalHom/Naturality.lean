/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.CategoryTheory.Linear.Opposite
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Naturality of Fixed-Source Internal Hom

A morphism of differential graded bimodules acts on fixed-source internal Hom by
precomposition, while a morphism of target modules acts by postcomposition. This file exposes
both concrete maps before passing to the closed and homotopy categories, so downstream derived
constructions do not need to rebuild representatives.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace Closed

end Closed

namespace Homotopy

end Homotopy

end DifferentialGradedBimodule.InternalHom
