/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.MapObstruction
import StacksCheckRecall

/-!
# Obstruction to lifting a map of complexes along a square-zero surjection

On a site, a map `α₀ : K₀ ⟶ L₀` in `D(𝒪₀)` obtained by derived tensor with a square-zero
quotient of ring sheaves lifts to a map in `D(𝒪)` if and only if its canonical obstruction
class in `Ext⁽1⁾` vanishes.
-/

public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open DerivedCategory


open SheafOfModules.RingedSite
open scoped CategoryTheory.DerivedCategory.DerivedTensor
open scoped DerivedExt

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

-- Local instance justification (defeq pin): `moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `ModuleDerived`, `singleFunctor`, `DerivedTensor.Right.functor`, and `moduleDerivedAdjunction` must share that same derived-category instance.

-- Local instance justification (defeq pin): the commutative-sheaf presentation uses the same standard derived-category owner, exposed through the site-level spelling.

-- Local instance justification (defeq pin): `monoidalCategory` is reducible to `KFlat.monoidalCategory` at the pinned `moduleCat_hasDerivedCategory`; `ρ_`, whiskering, `tensorLeft`, `mapUnitIso`, and the Ext target of `mapObstruction` must share that tensor.

/- Lemma 91.16.6: Let `C` be a site. Let `π : 𝒪 ⟶ 𝒪₀` be a surjection of sheaves of rings
whose kernel is an ideal sheaf `ℐ` of square zero. Let `K, L` be objects of `D⁻(𝒪)`, and set
`K₀ = K ⊗ᴸ 𝒪₀` and `L₀ = L ⊗ᴸ 𝒪₀` in `D⁻(𝒪₀)`. Given `α₀ : K₀ ⟶ L₀` in `D(𝒪₀)` there is a
canonical element `o(α₀)` in `Ext⁽1⁾(K₀, L₀ ⊗ᴸ ℐ)` whose vanishing is necessary and sufficient
for the existence of a map `α : K ⟶ L` in `D(𝒪)` with `α₀ = α ⊗ᴸ id`. The class `o(α₀)` is
`mapObstruction π h_sq α₀`, and `α ⊗ᴸ id` is `(tensorO0 π).map α`. -/

end RingedSite.Hom.ModuleDerived
