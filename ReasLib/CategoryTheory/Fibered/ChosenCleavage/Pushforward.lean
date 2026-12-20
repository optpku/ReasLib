/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Fiber.Opposite
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Pushforwards from a cleavage of the opposite projection

An explicit cleavage supplies pushforward objects, cocartesian arrows, compatible
comparisons, and maps on fibre automorphisms. Selected pushforwards specialize
these constructions to the cleavage chosen from fibredness.
-/

@[expose] public section

open CategoryTheory Opposite Under

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C]
variable {F : Type u₂} [Category.{v₂} F]

namespace CategoryTheory.Functor.Cleavage

open Fiber

variable {p : F ⥤ C}

/-- The supplied pushforward of a fibre object along a base arrow, obtained from the supplied
cleavage of `p.op`. -/
noncomputable def pushforwardObj (χ : p.op.Cleavage) {U V : C} (f : U ⟶ V)
    (x : p.Fiber U) : p.Fiber V :=
  fromOp (χ.reindexObj f.op (toOp x))

/-- The supplied cocartesian lift `x ⟶ f_* x`, as the unopposite of the supplied cartesian arrow
of `p.op`. -/
noncomputable def pushforwardHom (χ : p.op.Cleavage) {U V : C} (f : U ⟶ V)
    (x : p.Fiber U) : x.1 ⟶ (pushforwardObj χ f x).1 :=
  (χ.cartesianHom f.op (toOp x)).unop

/-- The supplied pushforward arrow is strongly cocartesian over its base arrow. -/
theorem pushforwardHom_isStronglyCocartesian (χ : p.op.Cleavage)
    {U V : C} (f : U ⟶ V) (x : p.Fiber U) :
    p.IsStronglyCocartesian f (pushforwardHom χ f x) := by
  have unopLift {baseSource baseTarget : Cᵒᵖ} {source target : Fᵒᵖ}
      {base : baseSource ⟶ baseTarget} {arrow : source ⟶ target}
      (certificate : p.op.IsHomLift base arrow) :
      p.IsHomLift base.unop arrow.unop := by
    cases certificate
    exact IsHomLift.map _
  have opLift {baseSource baseTarget : C} {source target : F}
      {base : baseSource ⟶ baseTarget} {arrow : source ⟶ target}
      (certificate : p.IsHomLift base arrow) :
      p.op.IsHomLift base.op arrow.op := by
    cases certificate
    exact IsHomLift.map _
  have certificate := (χ.reindexLift f.op (toOp x)).isStronglyCartesian
  refine { toIsHomLift := unopLift certificate.toIsHomLift
           universal_property' := ?_ }
  intro target base arrow arrowLift
  have oppositeLift : p.op.IsHomLift (base.op ≫ f.op) arrow.op := by
    simpa only [op_comp] using opLift arrowLift
  obtain ⟨factor, ⟨factorLift, factorization⟩, uniqueness⟩ :=
    @IsStronglyCartesian.universal_property' _ _ _ _ p.op _ _ _ _
      f.op (χ.cartesianHom f.op (toOp x)) certificate
      (op target) base.op arrow.op oppositeLift
  refine ⟨factor.unop, ⟨unopLift factorLift, ?_⟩, ?_⟩
  · exact congrArg Quiver.Hom.unop factorization
  · intro candidate candidateProperty
    apply Quiver.Hom.op_inj
    exact uniqueness candidate.op
      ⟨opLift candidateProperty.1, congrArg Quiver.Hom.op candidateProperty.2⟩

end CategoryTheory.Functor.Cleavage

namespace CategoryTheory.Functor.Chosen

open Fiber

/-- The selected pushforward of a fibre object along a base arrow, obtained from the chosen
cleavage of `p.op`. -/
noncomputable def pushforwardObj (p : F ⥤ C) [p.op.IsFibered] {U V : C} (f : U ⟶ V)
    (x : p.Fiber U) : p.Fiber V :=
  Cleavage.pushforwardObj (Cleavage.ofIsFibered p.op) f x

/-- The selected cocartesian lift `x ⟶ f_* x`, as the unopposite of the chosen cartesian arrow
of `p.op`. -/
noncomputable def pushforwardHom (p : F ⥤ C) [p.op.IsFibered] {U V : C} (f : U ⟶ V)
    (x : p.Fiber U) : x.1 ⟶ (pushforwardObj p f x).1 :=
  Cleavage.pushforwardHom (Cleavage.ofIsFibered p.op) f x

/-- The selected pushforward arrow satisfies the strongly cocartesian universal property
over its base arrow. -/
private theorem pushforwardHom_stronglyCocartesian (p : F ⥤ C) [p.op.IsFibered]
    {U V : C} (f : U ⟶ V) (x : p.Fiber U) :
    p.IsStronglyCocartesian f (pushforwardHom p f x) :=
  Cleavage.pushforwardHom_isStronglyCocartesian (Cleavage.ofIsFibered p.op) f x

/-- The selected pushforward arrow is strongly cocartesian over its base arrow. -/
instance pushforwardHom.isStronglyCocartesian (p : F ⥤ C) [p.op.IsFibered]
    {U V : C} (f : U ⟶ V) (x : p.Fiber U) :
    p.IsStronglyCocartesian f (pushforwardHom p f x) :=
  pushforwardHom_stronglyCocartesian p f x

end CategoryTheory.Functor.Chosen
