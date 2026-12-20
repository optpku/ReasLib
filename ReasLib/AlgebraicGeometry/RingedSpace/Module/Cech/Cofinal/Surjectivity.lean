/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.Surjectivity
public import ReasLib.Topology.Opens.Instances
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofinal Cech vanishing for modules on a ringed space

This leaf specializes the site-level degreewise predicate and its degree-one surjectivity theorem
through the canonical underlying additive sheaf of a module.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}}

/-- A module sheaf has cofinally vanishing degree-`p` Cech cohomology at an open subset when its
underlying additive sheaf has the site-level property. -/
@[stacks 01EU "cofinal module Cech vanishing"]
abbrev VanishesCofinally
    (F : X.Modules) (U : Opens X.carrier) (p : ℕ) : Prop :=
  CategoryTheory.Sheaf.Cech.VanishesCofinally.{u}
    ((moduleUnderlyingSheaf X).obj F) U p

namespace VanishesCofinally

end VanishesCofinally

end AlgebraicGeometry.RingedSpace.ModuleCech
