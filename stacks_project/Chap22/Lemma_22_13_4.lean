/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Adjunction
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

variable (N : CochainComplex (ModuleCat.{v} R) ℤ)

/- Lemma 22.13.4 (0FQ6): morphisms from a left DG module into the internal Hom from a
right DG module are canonically equivalent to morphisms out of their relative tensor complex;
the Koszul tensor-order convention is built into the concrete owner. -/

/- The equivalence is functorial in both variables through the concrete tensor--Hom
adjunction. -/

end DifferentialGradedModule.InternalHom
