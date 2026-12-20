/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coefficient factors of graded modules

The scalar-extension units along a finite family of ring maps combine into a
comparison map from a module to the product of its scalar extensions, viewed
over the original ring. When the coefficient ring splits as a product of
fields, `intermediateBettiNumbersIndependent` states that the dimensions
over the field factors agree in each degree strictly between zero and a given
bound.
-/

@[expose] public section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

noncomputable section

universe u

namespace WeilCohomology.CoefficientFactors

/-- The canonical map from a module to the product of its scalar extensions along a
finite family of coefficient maps. -/
def comparison {A : Type u} [CommRing A] {r : ℕ}
    (K : Fin r → Type u) [∀ i, CommRing (K i)]
    (σ : ∀ i, A →+* K i) (M : ModuleCat.{u} A) :
    M ⟶ ModuleCat.of A
      (∀ i, (ModuleCat.restrictScalars (σ i)).obj
        ((ModuleCat.extendScalars (σ i)).obj M)) :=
  ModuleCat.ofHom <| LinearMap.pi fun i ↦
    ((ModuleCat.extendRestrictScalarsAdj (σ i)).unit.app M).hom

/-- The assertion that the dimensions of all intermediate coefficient factors agree. This
names the open question without asserting that it holds. -/
def intermediateBettiNumbersIndependent {A : Type u} [CommRing A] {r : ℕ}
    (K : Fin r → Type u) [∀ i, Field (K i)]
    (σ : ∀ i, A →+* K i) (hr : 0 < r)
    (hσ : Function.Bijective (RingHom.pi σ))
    (M : ℤ → ModuleCat.{u} A) [∀ n, Module.Finite A (M n)] (d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < d → ∀ i j,
    Module.finrank (K i) ((ModuleCat.extendScalars (σ i)).obj (M (n : ℤ))) =
      Module.finrank (K j) ((ModuleCat.extendScalars (σ j)).obj (M (n : ℤ)))

end WeilCohomology.CoefficientFactors
