/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SquareZeroLift.IsoClass
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SquareZeroLift.Automorphisms
import StacksCheckRecall

/-!
# Automorphisms and isomorphism classes of first-order lifts of complexes

On a site, for a locally surjective square-zero map `π : 𝒪 ⟶ 𝒪₀` of ring sheaves with kernel
ideal `ℐ`, a lift of `K₀` in `D⁻(𝒪₀)` is a pair `(K, α₀)` with `K` in `D⁻(𝒪)` and
`α₀ : K ⊗ᴸ 𝒪₀ ≅ K₀` in `D(𝒪₀)`. Automorphisms of a given lift are the cokernel of a canonical
map `Ext⁽-1⁾(K₀, K₀) → Hom(K₀, K₀ ⊗ᴸ ℐ)`. If a lift exists, isomorphism classes of lifts are
a principal homogeneous space under `Ext⁽1⁾(K₀, K₀ ⊗ᴸ ℐ)`.
-/

@[expose] public section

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

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]

variable {𝒪 𝒪₀ : Sheaf J CommRingCat.{w}} (π : 𝒪 ⟶ 𝒪₀)
variable [Sheaf.IsLocallySurjective π]
variable (h_sq : KernelIdeal.IsSquareZero π)

/- Lemma 91.16.7 (1): The automorphism group of a bounded-above lift is canonically the
cokernel of the negative first-extension boundary, with its canonical lifting specification. -/

/- Lemma 91.16.7 (2): If a lift exists, its isomorphism classes form the canonical additive
torsor under the first-extension group, with differences given by comparison obstructions. -/

end RingedSite.Hom.ModuleDerived
