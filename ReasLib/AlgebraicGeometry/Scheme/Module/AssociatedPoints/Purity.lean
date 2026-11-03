/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Purity of modules over schemes

Purity along a fibre excludes elementary impurities, while universal purity excludes all
impurities. Relative purity requires the corresponding condition over every point of the base.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme
