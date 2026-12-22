/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Cleavage
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison

/-!
# Forward comparison of categorical-pullback fibers

For an explicit cleavage on the right leg, this module strictifies the right
component of a fiber of the first categorical-pullback projection.  It owns the
object, arrow, and functor computations for that choice-explicit comparison.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The structural isomorphism from the strict base point `u.obj U` to the right component of an
object in the fiber of `π₁ u p` over `U`. -/
noncomputable def Fiber.forward.iso
    (u : C ⥤ D) (p : S ⥤ D) {U : C}
    (X : (π₁ u p).Fiber U) :
    u.obj U ≅ p.obj X.1.snd :=
  eqToIso (congrArg u.obj X.2).symm ≪≫ X.1.iso

/-- The right component of a categorical-pullback object, regarded as an object of the fiber over
its actual image under `p`. -/
def Fiber.forward.obj
    (u : C ⥤ D) (p : S ⥤ D) {U : C}
    (X : (π₁ u p).Fiber U) :
    p.Fiber (p.obj X.1.snd) :=
  ⟨X.1.snd, rfl⟩

/-- Strictify the right component of a fiber object using a specified cleavage on `p`. -/
noncomputable def Fiber.forward.strict
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage) {U : C}
    (X : (π₁ u p).Fiber U) :
    p.Fiber (u.obj U) :=
  χ.reindexObj (Fiber.forward.iso u p X).hom
    (Fiber.forward.obj u p X)

/-- The selected cartesian arrow from the strictified right component back to the original right
component. -/
noncomputable def Fiber.forward.cartesian
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage) {U : C}
    (X : (π₁ u p).Fiber U) :
    (Fiber.forward.strict u p χ X).1 ⟶ X.1.snd :=
  χ.cartesianHom (Fiber.forward.iso u p X).hom
    (Fiber.forward.obj u p X)

/-- The selected strictification arrow over the structural base isomorphism, promoted to an
explicit isomorphism by the canonical comparison with the identity cartesian arrow. -/
noncomputable def Fiber.forward.cartesianIso
    (u : C ⥤ D) (p : S ⥤ D) (χ : p.Cleavage) {U : C}
    (X : (π₁ u p).Fiber U) :
    (Fiber.forward.strict u p χ X).1 ≅ X.1.snd :=
  Functor.IsStronglyCartesian.DomainIso.ofBaseIso
    (g := Fiber.forward.iso u p X) p
    (Category.comp_id (Fiber.forward.iso u p X).hom).symm
    (𝟙 X.1.snd) (Fiber.forward.cartesian u p χ X)
    (inferInstance :
      p.IsStronglyCartesian (𝟙 (p.obj X.1.snd)) (𝟙 X.1.snd))
    (χ.reindexLift (Fiber.forward.iso u p X).hom
      (Fiber.forward.obj u p X)).isStronglyCartesian

end Limits.CategoricalPullback

end CategoryTheory
