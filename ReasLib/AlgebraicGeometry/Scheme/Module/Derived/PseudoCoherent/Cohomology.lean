/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

@[expose] public section

/-!
# Cohomology of pseudo-coherent derived modules on schemes

Pseudo-coherence of a derived module on a scheme controls the quasicoherence of its
cohomology sheaves.
-/

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.PseudoCoherent

variable {X : Scheme.{u}} {E : RingedSpace.ModuleDerived X.toRingedSpace} {m i : ℤ}

end AlgebraicGeometry.Scheme.ModuleDerived.PseudoCoherent
