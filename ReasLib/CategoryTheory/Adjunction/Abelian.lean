/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.CategoryTheory.Functor.Exactness.Faithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian consequences of adjunctions

This leaf isolates exactness, injectivity, and enough-injectives consequences of an
adjunction between abelian categories.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Adjunction

section

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {L : A ⥤ B} {R : B ⥤ A}

namespace RightAdjoint

end RightAdjoint

end

end Adjunction

namespace Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

end Functor

namespace Adjunction

section

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {u : A ⥤ B} {v : B ⥤ A} [v.Additive]

namespace LeftAdjoint

end LeftAdjoint

end

section

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {u : A ⥤ B} {v : B ⥤ A}

namespace RightAdjoint

end RightAdjoint

end

section

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {u : A ⥤ B} {v : B ⥤ A} [v.Additive]

namespace RightAdjoint

end RightAdjoint

end

end Adjunction

end CategoryTheory
