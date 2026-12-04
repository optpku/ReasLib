/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.NativeGlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SpacesGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.QCoh.DerivedDescent

/-!
# Imports for derived global sections on simplicial algebraic spaces

This module collects imports for derived global sections of modules on ringed topoi
and the derived and Grothendieck abelian category framework for modules on the
spaces-étale site. It also re-exports the framework for unbounded quasi-coherent
descent along fppf hypercoverings.
-/

@[expose] public section

open CategoryTheory
open Functor
open RingedSite.ToposHom.NativeDerived
open scoped Simplicial

noncomputable section

set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial
