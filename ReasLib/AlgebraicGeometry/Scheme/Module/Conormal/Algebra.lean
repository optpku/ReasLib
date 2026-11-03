/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.AssociatedGraded
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Conormal algebras of scheme morphisms

The conormal algebra is the associated graded algebra sheaf of the kernel of the
inverse-image structure-sheaf map.  Its homogeneous pieces are canonically the
sheafified scalar extensions of the successive kernel-ideal quotients.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open SheafOfModules.RingedSite

variable {X Z : Scheme.{u}}

namespace ConormalAlgebra

end ConormalAlgebra

end AlgebraicGeometry.Scheme
