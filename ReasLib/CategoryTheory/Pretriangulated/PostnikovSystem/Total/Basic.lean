/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Basic

/-!
# Total Category of Finite Postnikov Systems

This leaf packages finite rows and Postnikov systems on them into a
Grothendieck-style total category. It owns the category structure and its
component laws. The forgetful functor to finite rows is developed in
`Total.Forget`.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- The total space of finite Postnikov systems of length `n`: an object consists of a finite
row and a Postnikov system on that row. -/
@[stacks 0D7Z "total category of finite Postnikov systems"]
structure Total (D : Type u) [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
    (n : ℕ) where
  /-- The underlying finite row. -/
  base : ComposableArrows D n
  /-- The Postnikov system carried by the finite row. -/
  system : PostnikovSystem base

namespace Total

variable {n : ℕ}

/-- A morphism in the total category consists of a map of finite rows and a compatible
Postnikov-system morphism above it. -/
@[stacks 0D7Z "morphism in the total category of finite Postnikov systems"]
structure Hom (P Q : Total D n) where
  /-- The underlying morphism of finite rows. -/
  base : P.base ⟶ Q.base
  /-- The compatible morphism between the carried Postnikov systems. -/
  systemMap : PostnikovSystem.Morphism P.system Q.system base

namespace Hom

variable {P Q R : Total D n}

end Hom

end Total
end CategoryTheory.PostnikovSystem
