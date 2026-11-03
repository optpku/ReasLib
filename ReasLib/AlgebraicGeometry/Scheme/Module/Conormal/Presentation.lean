/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.SquareZeroExtension

/-!
# Presentation maps for conormal sheaves of schemes

A commutative square of scheme morphisms induces an adjoint-side map between the presentation
sheaves of first-order thickenings. This map commutes with the projections to the structure
sheaves.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {X X' Y Y' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Conormal
