/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flasque
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal
public import ReasLib.Topology.Sheaf.Cohomology.Cech
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Vanishing of module-valued Čech cohomology

This leaf owns the module-sheaf bridge from flasqueness to positive-degree Čech vanishing.  The
underlying additive sheaf and the generic topological Čech theorem are imported directly, so the
owner is independent of the numbered Chapter 20 files.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace ModuleCech

variable {ι : Type u}

/-- An `𝒪_X`-module is Čech-acyclic when its positive-degree Čech cohomology vanishes for every
indexed family of opens.  Each family is canonically a covering of its union. -/
@[stacks 01EV "Cech-acyclic module sheaves"]
def IsAcyclic (ℱ : X.Modules) : Prop :=
  ∀ {ι : Type u} (𝒰 : ι → Opens X.carrier) (p : ℕ),
    0 < p → IsZero (moduleCechCohomology 𝒰 ℱ p)

namespace IsAcyclic

end IsAcyclic

end ModuleCech

end AlgebraicGeometry.RingedSpace

end
