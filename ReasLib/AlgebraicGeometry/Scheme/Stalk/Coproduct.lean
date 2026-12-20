/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Coproducts of spectra of scheme stalks

This file defines the coproduct of the spectra of all stalk rings of a scheme
and its canonical comparison morphism to the scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The coproduct, indexed by the points of `X`, of the spectra of the stalk rings of `X`. -/
noncomputable def stalkSpectrumCoproduct (X : Scheme.{u}) : Scheme.{u} :=
  ∐ fun x : X ↦ Spec (X.presheaf.stalk x)

/-- The canonical morphism from the coproduct of the spectra of the stalks of `X` to `X`. -/
noncomputable def stalkSpectrumCoproductTo (X : Scheme.{u}) :
    stalkSpectrumCoproduct X ⟶ X :=
  Limits.Sigma.desc (fun x : X ↦ X.fromSpecStalk x)

/-- The stalk-spectrum coproduct map is the coproduct descent map of the canonical stalk legs. -/
theorem stalkSpectrumCoproductTo_def (X : Scheme.{u}) :
    stalkSpectrumCoproductTo X =
      Limits.Sigma.desc (fun x : X ↦ X.fromSpecStalk x) := rfl

end AlgebraicGeometry
