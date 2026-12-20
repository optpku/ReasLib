/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of modules without a same-universe restriction

The monoidal structure on `ModuleCat R` requires the module carrier and the ring to live in the
same universe because its unit is `R`.  The tensor bifunctor itself has no such restriction.  This
file exposes that smaller piece of structure across arbitrary carrier universes; it is the
appropriate owner for constructions, such as total tensor complexes, which never use the
monoidal unit.
-/

@[expose] public section

noncomputable section

universe u v w x y uJ vJ

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ModuleCat.TensorProduct

variable (R : Type u) [CommRing R]

/-- The tensor product of two `R`-modules in possibly different carrier universes. -/
abbrev obj (M : ModuleCat.{v} R) (N : ModuleCat.{w} R) : ModuleCat.{max v w} R :=
  ModuleCat.of R (_root_.TensorProduct R M N)

/-- The map on tensor products induced by a pair of module morphisms. -/
def map {M M' : ModuleCat.{v} R} {N N' : ModuleCat.{w} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    obj R M N ⟶ obj R M' N' :=
  ModuleCat.ofHom (_root_.TensorProduct.map f.hom g.hom)

/-- Exchange the two middle factors in a fourfold tensor product and insert the Koszul sign
determined by their degrees. -/
def koszulShuffle (M : ModuleCat.{v} R) (N : ModuleCat.{w} R)
    (P : ModuleCat.{x} R) (Q : ModuleCat.{y} R) (degreeN degreeP : ℤ) :
    obj R (obj R M N) (obj R P Q) ⟶ obj R (obj R M P) (obj R N Q) :=
  ModuleCat.ofHom
    ((degreeN * degreeP).negOnePow •
      (_root_.TensorProduct.tensorTensorTensorComm R M N P Q).toLinearMap)

/-- Construct a morphism out of a tensor product from a curried `R`-bilinear map. -/
def lift {M : ModuleCat.{v} R} {N : ModuleCat.{w} R} {P : ModuleCat.{max v w} R}
    (f : M →ₗ[R] N →ₗ[R] P) : obj R M N ⟶ P :=
  ModuleCat.ofHom (_root_.TensorProduct.lift f)

/-- Construct a morphism out of a tensor product from a function and its bilinearity laws. -/
def liftOfBilinear {M : ModuleCat.{v} R} {N : ModuleCat.{w} R}
    {P : ModuleCat.{max v w} R}
    (f : M → N → P)
    (map_add_left : ∀ m₁ m₂ n, f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (map_smul_left : ∀ (r : R) m n, f (r • m) n = r • f m n)
    (map_add_right : ∀ m n₁ n₂, f m (n₁ + n₂) = f m n₁ + f m n₂)
    (map_smul_right : ∀ (r : R) m n, f m (r • n) = r • f m n) :
    obj R M N ⟶ P :=
  lift R (LinearMap.mk₂ R f map_add_left map_smul_left map_add_right map_smul_right)

end ModuleCat.TensorProduct
