/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Category
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.RingTheory.AdicCompletion.CompleteModule

/-!
# Stalks and adic completion of coherent formal modules

This module reexports the category of coherent formal modules and the theory
of ideal subobjects and their stalks. It also makes available the theory of
adic completeness for modules, which supplies the algebraic setting for
inverse limits at stalks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
