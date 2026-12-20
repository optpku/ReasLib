/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Factorization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing functors from a cleavage

This leaf constructs the action on fiber morphisms from cartesian factorization and packages it
as the reindexing functor. Computation, uniqueness, identity, and composition laws form the public
interface; downstream code should not unfold the chosen factor.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

open Functor Fiber

namespace Functor.Cleavage

variable {p : S ⥤ C}

set_option backward.privateInPublic true in
/-- The ambient total-category arrow selected by cartesian factorization when reindexing a fiber
morphism. This private owner supplies the non-Prop payload of `reindexMap`. -/
private noncomputable def reindexMapHom (chi : p.Cleavage)
    {U V : C} (f : V ⟶ U) {x y : Fiber p U} (phi : x ⟶ y) :
    (chi.reindexObj f x).1 ⟶ (chi.reindexObj f y).1 :=
  @IsStronglyCartesian.map C S _ _ p V U (chi.reindexObj f y).1 y.1
    f (chi.cartesianHom f y) (chi.reindexLift f y).isStronglyCartesian
    V (chi.reindexObj f x).1 (𝟙 V) f (Category.id_comp f).symm
    (chi.cartesianHom f x ≫ phi.1)
    (@IsHomLift.comp_lift_id_right' C S _ _ p V U
      (chi.reindexObj f x).1 x.1 y.1 f (chi.cartesianHom f x)
      (chi.reindexLift f x).isStronglyCartesian.toIsHomLift U phi.1 phi.2)

end Functor.Cleavage

end CategoryTheory

/- The standard notation for the reindexing functor along `f`. The explicit cleavage prevents a
noncanonical choice from being hidden at the reusable API boundary. -/
notation:90 f:91 "⁎[" chi "]" =>
  CategoryTheory.Functor.Cleavage.reindex chi f

/- The object form is a separate notation production because at this precedence Lean does not
parse `f⁎[chi] x` as coercion-based application of the functor notation. -/
notation:90 f:91 "⁎[" chi "] " x:90 =>
  CategoryTheory.Functor.Cleavage.reindexObj chi f x
