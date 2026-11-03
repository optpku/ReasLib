/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SymmetricAlgebra

/-!
# Symmetric algebras of quasi-coherent modules on algebraic spaces

The sectionwise symmetric algebra of a quasi-coherent module sheaf on the small
étale site is a quasi-coherent algebra over the structure sheaf.
-/

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

