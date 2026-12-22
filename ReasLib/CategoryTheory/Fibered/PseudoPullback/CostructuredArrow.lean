/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Comma indices of a based pseudo-pullback

The reverse index construction pulls back the given object of the second category along the
base map of a comma arrow. The target groupoid fibration supplies the actual vertical comparison
between the two Cartesian lifts. These are the index data needed to transport direct-image
sections through a base-change square.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped BasedFunctor
noncomputable section

universe u v uX vX uY vY uS vS
namespace CategoryTheory.BasedCategory.PseudoPullback.CostructuredArrow

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)

/-- Comma indices of the original first functor at the image of the specified object. -/
abbrev target (y : Y.obj) :=
  CategoryTheory.CostructuredArrow F.toFunctor (G.obj y)

section Reverse
variable [Functor.IsFibered.InGroupoids Y.p] [Functor.IsFibered.InGroupoids S.p]

/-- A groupoid fibration's given Cartesian data may be read at any specified lift of the
same base arrow. This transports its existing witness, without asserting a new lifting factory. -/
theorem cartesianOfHomLift {A : Type*} [Category A] (p : A ⥤ C)
    [Functor.IsFibered.InGroupoids p] {R T : C} (r : R ⟶ T)
    {a b : A} (f : a ⟶ b) [p.IsHomLift r f] : p.IsCartesian r f := by
  subst_hom_lift p r f
  infer_instance

/-- The actual base arrow of a comma index, with the based-functor endpoint equalities. -/
def reverseBase (y : Y.obj) (a : target F G y) : X.p.obj a.left ⟶ Y.p.obj y :=
  eqToHom (F.w_obj a.left).symm ≫ S.p.map a.hom ≫ eqToHom (G.w_obj y)

/-- Pull back the supplied second-side object by the actual base arrow. -/
def reversePoint (y : Y.obj) (a : target F G y) : Y.obj :=
  Functor.IsPreFibered.pullbackObj (p := Y.p) rfl (reverseBase F G y a)

/-- The given fibration's actual Cartesian arrow from that pullback to the original object. -/
def reverseArrow (y : Y.obj) (a : target F G y) : reversePoint F G y a ⟶ y :=
  Functor.IsPreFibered.pullbackMap (p := Y.p) rfl (reverseBase F G y a)

/-- The base arrow needed to map the actual pulled-back second objects. -/
def reverseMapBase (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    Y.p.obj (reversePoint F G y a) ⟶ X.p.obj b.left :=
  eqToHom (Functor.IsPreFibered.pullbackObj_proj rfl (reverseBase F G y a)) ≫
    X.p.map k.left

section Limits

universe uA vA
variable {A : Type uA} [Category.{vA} A]

/-- The original coefficient diagram on the comma index of the first functor. -/
abbrev targetDiagram (y : Y.obj) (P : X.objᵒᵖ ⥤ A) : (target F G y)ᵒᵖ ⥤ A :=
  (CategoryTheory.CostructuredArrow.proj F.toFunctor (G.obj y)).op ⋙ P

end Limits

end Reverse
end CategoryTheory.BasedCategory.PseudoPullback.CostructuredArrow
