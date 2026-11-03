/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AbelianSheaf.LowerShriek
import StacksCheckRecall

/-!
# Lower shriek of abelian sheaves on categories fibred in groupoids

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` has a left adjoint
`f_!` to inverse image on abelian sheaves. If the 1-morphism is faithful and the source
has equalizers, then `f_!` is exact and inverse image preserves injective objects, for
every standard topology `τ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

section

variable {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)

variable [HasWeakSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]

/- Lemma 96.17.5 (1): the inverse image `f⁻¹` of abelian sheaves along a 1-morphism of
categories fibred in groupoids over `(Sch/S)_fppf` has a left adjoint `f_!` for every
standard topology `τ`. -/

end

section

variable {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)
variable [Functor.Faithful (toFunctor f)] [HasEqualizers X.total]

variable [HasSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]

/- Lemma 96.17.5 (2): if a 1-morphism `f : X ⟶ Y` of categories fibred in groupoids
over `(Sch/S)_fppf` is faithful and `X` has equalizers, then the associated lower
shriek `f_!` of abelian sheaves is exact for every standard topology `τ`. -/

/- Lemma 96.17.5 (3): if a 1-morphism `f : X ⟶ Y` of categories fibred in groupoids
over `(Sch/S)_fppf` is faithful and `X` has equalizers, then inverse image of abelian
sheaves preserves injective objects for every standard topology `τ`. -/

end

end AlgebraicGeometry.GroupoidsOver
