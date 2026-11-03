/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.QCoh.Basic
public import ReasLib.AlgebraicGeometry.SimplicialScheme.CechNerve
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Constant
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Constant extension of quasi-coherent modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject CategoryTheory.ObjectProperty Opposite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

end AlgebraicGeometry.SimplicialObject
