/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-! # Self fibre powers and pairwise diagonals -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Recursive data for the `n`-fold fibre product of `f : U ⟶ X` over `X`, together with
its structure morphism to `X`. -/
noncomputable def selfFibrePowerData {U X : AlgebraicSpace S} (f : U ⟶ X) :
    ℕ → (W : AlgebraicSpace S) × (W ⟶ X)
  | 0 => ⟨X, 𝟙 X⟩
  | n + 1 =>
    ⟨pullback (selfFibrePowerData f n).2 f,
      pullback.fst (selfFibrePowerData f n).2 f ≫ (selfFibrePowerData f n).2⟩

/-- The `n`-fold fibre product of `f : U ⟶ X` over `X`. The `0`-fold product is `X`
and the successor is the binary pullback of the previous structure morphism along `f`. -/
noncomputable def selfFibrePower {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    AlgebraicSpace S :=
  (selfFibrePowerData f n).1

/-- The structure morphism of the `n`-fold fibre product of `f` over `X`. -/
noncomputable def selfFibrePowerToBase {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    selfFibrePower f n ⟶ X :=
  (selfFibrePowerData f n).2

/-- The `0`-fold fibre product of `f` is the base `X`. -/
theorem selfFibrePower_zero {U X : AlgebraicSpace S} (f : U ⟶ X) :
    selfFibrePower f 0 = X :=
  rfl

/-- The successor fibre product is the binary pullback of the previous structure morphism
along `f`. -/
theorem selfFibrePower_succ {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    selfFibrePower f (n + 1) = pullback (selfFibrePowerToBase f n) f :=
  rfl

/-- The structure morphism of the `0`-fold fibre product is the identity of `X`. -/
theorem selfFibrePowerToBase_zero {U X : AlgebraicSpace S} (f : U ⟶ X) :
    selfFibrePowerToBase f 0 = 𝟙 X :=
  rfl

/-- The structure morphism of a successor fibre product is `pullback.fst ≫` the previous
structure morphism. -/
theorem selfFibrePowerToBase_succ {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    selfFibrePowerToBase f (n + 1) =
      pullback.fst (selfFibrePowerToBase f n) f ≫ selfFibrePowerToBase f n :=
  rfl

/-- The `i`-th projection of the `n`-fold fibre product of `f` onto `U`. -/
noncomputable def selfFibrePowerπ {U X : AlgebraicSpace S} (f : U ⟶ X) :
    (n : ℕ) → Fin n → (selfFibrePower f n ⟶ U)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    if h : i.val = n then
      pullback.snd (selfFibrePowerToBase f n) f
    else
      pullback.fst (selfFibrePowerToBase f n) f ≫
        selfFibrePowerπ f n ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h⟩

end AlgebraicGeometry.AlgebraicSpace
