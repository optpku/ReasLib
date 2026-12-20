/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Crystals in quasi-coherent modules on a pre-relation diagram of schemes

A set-theoretic pre-relation diagram of schemes consists of objects `X_i` and morphisms
`f_φ : X_{i'} ⟶ X_i`. A crystal in quasi-coherent modules is a family of quasi-coherent
sheaves `F_i` together with comparison isomorphisms `α_φ : f_φ^* F_i ≅ F_{i'}`, with no
cocycle condition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A set-theoretic pre-relation diagram of schemes, with objects indexed by `index` and
morphisms `f_φ : X_{src φ} ⟶ X_{dst φ}` indexed by `arrow`. -/
structure RelDiagram where
  /-- The index set of objects. -/
  index : Type u
  /-- The index set of morphisms. -/
  arrow : Type u
  /-- The source index `i'` of a morphism `f_φ : X_{i'} ⟶ X_i`. -/
  src : arrow → index
  /-- The target index `i` of a morphism `f_φ : X_{i'} ⟶ X_i`. -/
  dst : arrow → index
  /-- The scheme `X_i` at each index. -/
  obj : index → Scheme.{u}
  /-- The morphism `f_φ : X_{src φ} ⟶ X_{dst φ}`. -/
  map (φ : arrow) : obj (src φ) ⟶ obj (dst φ)

namespace RelDiagram

/-- Reconstruct a pre-relation diagram from a map `j : Φ → I × I` with `j φ = (i, i')` and
morphisms `f_φ : X_{i'} ⟶ X_i`. -/
def of {I Φ : Type u} (j : Φ → I × I) (obj : I → Scheme.{u})
    (map : (φ : Φ) → obj (j φ).2 ⟶ obj (j φ).1) : RelDiagram.{u} where
  index := I
  arrow := Φ
  src φ := (j φ).2
  dst φ := (j φ).1
  obj := obj
  map := map

/-- The source index of `of j obj map` is the second component of `j φ`. -/
theorem of_src {I Φ : Type u} (j : Φ → I × I) (obj : I → Scheme.{u})
    (map : (φ : Φ) → obj (j φ).2 ⟶ obj (j φ).1) (φ : Φ) :
    (of j obj map).src φ = (j φ).2 := rfl

/-- The target index of `of j obj map` is the first component of `j φ`. -/
theorem of_dst {I Φ : Type u} (j : Φ → I × I) (obj : I → Scheme.{u})
    (map : (φ : Φ) → obj (j φ).2 ⟶ obj (j φ).1) (φ : Φ) :
    (of j obj map).dst φ = (j φ).1 := rfl

/-- The object family of `of j obj map` is the given family of schemes. -/
theorem of_obj {I Φ : Type u} (j : Φ → I × I) (obj : I → Scheme.{u})
    (map : (φ : Φ) → obj (j φ).2 ⟶ obj (j φ).1) :
    (of j obj map).obj = obj := rfl

/-- The morphism attached to `φ` by `of j obj map` is the given map `f_φ`. -/
theorem of_map {I Φ : Type u} (j : Φ → I × I) (obj : I → Scheme.{u})
    (map : (φ : Φ) → obj (j φ).2 ⟶ obj (j φ).1) (φ : Φ) :
    (of j obj map).map φ = map φ := rfl

namespace Crystal

namespace Hom

end Hom

end Crystal

end RelDiagram

end AlgebraicGeometry.Scheme
