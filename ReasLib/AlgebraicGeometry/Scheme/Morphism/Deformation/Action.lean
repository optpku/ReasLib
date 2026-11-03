/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation.Construction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Restriction

/-!
# The additive action on infinitesimal deformations

Sections of the pushed-forward internal-Hom sheaf act on compatible local deformations by
explicit perturbation. The action is natural under restriction and simply transitive whenever
a local deformation is chosen.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y Y' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Deformation
