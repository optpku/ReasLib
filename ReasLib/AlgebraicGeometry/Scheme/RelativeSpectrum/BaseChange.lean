/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Basic

/-!
# Base change for the relative-spectrum functor

This leaf records an explicit pullback datum for quasi-coherent algebra sheaves
and the resulting functorial base-change comparison for relative spectra.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S S' : Scheme.{u}}

/-- A point of the base change of a relative-spectrum functor along `g : S' ⟶ S`. -/
abbrev relativeSpectrumBaseChangePair
    (g : S' ⟶ S) (A : S.QcAlgebraUnder) (T : Scheme.{u}) : Type u :=
  Σ f' : T ⟶ S', A.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap (f' ≫ g).toShHom)

/-- The action on base-change relative-spectrum points induced by a morphism in `Schemeᵒᵖ`. -/
def relativeSpectrumBaseChangeFunctorMap
    (g : S' ⟶ S) (A : S.QcAlgebraUnder) {X Y : Schemeᵒᵖ} (a : X ⟶ Y) :
    relativeSpectrumBaseChangePair g A (unop X) →
      relativeSpectrumBaseChangePair g A (unop Y) :=
  fun x ↦
    (⟨unop a ≫ x.1, x.2 ≫ relativeSpectrumPairTargetMap (x.1 ≫ g) (unop a)⟩ :
      relativeSpectrumBaseChangePair g A (unop Y))

/-- A chosen pullback of a quasi-coherent algebra sheaf, specified by its universal mapping
property against structure-sheaf pushforwards. -/
structure RelativeSpectrumPullback
    (g : S' ⟶ S) (A : S.QcAlgebraUnder) (A' : S'.QcAlgebraUnder) where
  /-- Maps from the pulled-back algebra correspond to maps from the original algebra after
  composing with the base morphism. -/
  homEquiv :
    ∀ {T : Scheme.{u}} (f : T ⟶ S'),
      (A'.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap f.toShHom)) ≃
        (A.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap (f ≫ g).toShHom))
  /-- The comparison equivalences commute with precomposition of test schemes. -/
  homEquiv_naturality :
    ∀ {T T' : Scheme.{u}} (f : T' ⟶ S') (a : T ⟶ T')
      (φ : A'.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap f.toShHom)),
      homEquiv (a ≫ f) (φ ≫ relativeSpectrumPairTargetMap f a) =
        homEquiv f φ ≫ relativeSpectrumPairTargetMap (f ≫ g) a

end AlgebraicGeometry.Scheme
