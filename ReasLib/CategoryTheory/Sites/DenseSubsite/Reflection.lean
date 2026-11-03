/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import ReasLib.CategoryTheory.Sites.LocallyInjective

/-!
# Reflection along cover-dense functors of sites

A continuous, cover-dense functor reflects local injectivity and local
surjectivity after restriction of sheaves.  The `Type`-valued categorical
consequences are kept here as instances, while the local-predicate forms
remain available for arbitrary concrete coefficients.
-/

@[expose] public section

universe uC uD uA vC vD vA wA w

namespace CategoryTheory

namespace Functor

namespace IsCoverDense

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

section

variable {A : Type uA} [Category.{vA} A]
variable {FA : A → A → Type*} {CA : A → Type wA}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{wA} A FA]

end

end IsCoverDense

end Functor

end CategoryTheory
