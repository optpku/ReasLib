/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids
public import ReasLib.CategoryTheory.Fibered.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Closure

/-!
# Pseudo-pullback closure of groupoid-fibred based categories

Object-property closure of `BasedCategory.isFiberedInGroupoids` under the explicit chosen based
pseudo-pullback. The lifts and Cartesian factors below use the original cospan's fibration
fields, independently of the raw projection instances in `InGroupoids.PseudoPullback`.
-/

@[expose] public section

universe u v w vB uX vX uY vY uS vS

namespace CategoryTheory

open ObjectProperty
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace BasedCategory

namespace PseudoPullback.NativeCartesianLift

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

/-- Transport the original Cartesian field to a specified base arrow. This does not assert a
new universal property from which a factor could subsequently be chosen. -/
theorem cartesianOfHomLift {A : Type*} [Category A] (p : A ⥤ C)
    [Functor.IsFibered.InGroupoids p] {U V : C} (f : U ⟶ V)
    {a b : A} (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsCartesian f φ := by
  subst_hom_lift p f φ
  exact Functor.IsFibered.InGroupoids.all_isCartesian φ

section Lift

variable (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)

variable [X.p.IsFibered] [Y.p.IsFibered]

variable {U : C} 

end Lift

section Factor

variable [Functor.IsFibered.InGroupoids X.p] [Functor.IsFibered.InGroupoids Y.p]
variable (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
variable {U V : C} (f : U ⟶ V)

end Factor

end PseudoPullback.NativeCartesianLift

namespace isFiberedInGroupoids

end isFiberedInGroupoids

end BasedCategory

end CategoryTheory
