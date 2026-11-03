/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CohomologyIn

/-!
# Derived tensor with a quasi-coherent-cohomology complex on an algebraic space

The canonical DG derived-tensor functor `- ⊗^L_(endDGA K) K` of a complex of `𝒪_X`-modules
lands in `D_QCoh` whenever the homology sheaves of `K` are quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TensorWithObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
