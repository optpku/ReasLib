/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import stacks_project.Chap96.Definition_96_4_1_AssociatedTopology
public import stacks_project.Chap96.Definition_96_6_1_StructureSheaf

/-!
# Quasi-coherent modules on a category fibred in groupoids

A quasi-coherent `𝒪_𝒳`-module is a module sheaf on the fppf ringed site of a
category fibred in groupoids that is quasi-coherent in the sense of
`SheafOfModules.IsQuasicoherent`. The category of such sheaves is the
corresponding full subcategory `QCoh`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver
