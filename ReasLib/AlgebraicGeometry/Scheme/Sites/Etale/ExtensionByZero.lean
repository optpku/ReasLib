/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Small étale sheaf context for extension by zero

The public imports provide restriction on the small étale site, sheafification
for module-valued presheaves, and the categorical site pullback and module
sheaf constructions. The local context fixes schemes and a coefficient ring
for working with these constructions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u w u₁ v₁

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}}

variable {Λ : Type w} [Ring Λ]

end AlgebraicGeometry.Scheme
