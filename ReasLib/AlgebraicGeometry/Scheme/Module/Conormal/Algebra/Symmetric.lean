/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Total
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Conormal

/-!
# Symmetric algebra comparison for conormal algebras

The degree-one classes in the conormal algebra of an immersion induce a canonical morphism
from the symmetric algebra of the conormal sheaf to the total conormal algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ConormalAlgebra

variable {X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.ConormalAlgebra
