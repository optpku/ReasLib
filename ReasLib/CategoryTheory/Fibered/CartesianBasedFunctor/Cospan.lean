/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Composition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Core
import Mathlib.Tactic.CrossRefAttribute

/-!
# Heterogeneous cartesian transformations of cospans

`CartesianCospanTransform` is the cartesian analogue of `BasedCospanTransform`: its three
components are bundled cartesian functors, while the two comparison isomorphisms retain the
explicit pseudonaturality data.  This avoids passing the same cartesian-preservation proofs
separately to every pseudo-pullback consumer.
-/

@[expose] public section

universe u v
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂
universe uX₃ vX₃ uY₃ vY₃ uS₃ vS₃

namespace CategoryTheory

open BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {X₃ : BasedCategory.{vX₃, uX₃} C}
variable {Y₃ : BasedCategory.{vY₃, uY₃} C}
variable {S₃ : BasedCategory.{vS₃, uS₃} C}

namespace CartesianCospanTransform

variable {F₁ : CartesianBasedFunctor X₁.p S₁.p}
variable {G₁ : CartesianBasedFunctor Y₁.p S₁.p}
variable {F₂ : CartesianBasedFunctor X₂.p S₂.p}
variable {G₂ : CartesianBasedFunctor Y₂.p S₂.p}
variable {F₃ : CartesianBasedFunctor X₃.p S₃.p}
variable {G₃ : CartesianBasedFunctor Y₃.p S₃.p}

end CartesianCospanTransform

end CategoryTheory

/- Axiom audit: `toBased` only forgets proof-valued cartesian fields, while `ofBased` stores the
three supplied preservation witnesses without choosing any functor or comparison datum. -/
