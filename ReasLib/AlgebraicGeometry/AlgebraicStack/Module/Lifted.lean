/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small.RingedTopos
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.AffineFppf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Lifted fppf modules and small-étale flat base change

The base schemes lie in `u`, while coefficient rings and module section
carriers lie in `u + 1`. Flat base change is defined by the cartesian
small-étale comparison along every morphism over a flat scheme map.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty CategoryTheory.Limits Opposite
open FiberedCategoryOver.Groupoids RingedSite.Hom
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}} (X : GroupoidsOver S) 

end AlgebraicGeometry.AlgebraicStack
