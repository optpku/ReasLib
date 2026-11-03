/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Finite.Abelian
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# The associated-sheaf functor for finite graded modules

This file packages the existing associated module sheaf construction as functors on graded-module
categories and on coherent sheaves.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Proj.Associated

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

namespace FiniteType

end FiniteType

end AlgebraicGeometry.Proj.Associated
