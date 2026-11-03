/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.Module.Component
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Nerve
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent

/-!
# Quasi-coherent descent along the nerve of a groupoid scheme

Equivariant quasi-coherent modules correspond to quasi-coherent modules on the
simplicial Zariski site of the nerve.
-/

-- Exposed constructions use private implementation bodies without exporting their names.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty Opposite AlgebraicGeometry
open TopCat TopologicalSpace
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S)

end AlgebraicGeometry.GroupoidScheme
