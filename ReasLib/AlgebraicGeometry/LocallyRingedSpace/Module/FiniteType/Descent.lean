/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.LocalGeneration
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism

/-!
# Finite type and descent for module sheaves on locally ringed spaces

This module re-exports local generation for pullbacks of sheaves of modules and the category
of sheaves of modules over the structure sheaf of a locally ringed space. It also re-exports
flatness for morphisms of ringed spaces, defined by flatness of the induced maps on stalks.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

end AlgebraicGeometry.LocallyRingedSpace.Hom
