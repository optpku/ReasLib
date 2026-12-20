/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Components
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Absolute normalization of schemes over a base

Normalization and generic-point-preserving morphisms are regarded in the slice over a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization

/-- The coproduct of residue-field spectra is functorial in generic-point-preserving
morphisms of schemes. -/
def genericPointSpectrumCoproductMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproduct X ⟶ genericPointSpectrumCoproduct Y :=
  Sigma.desc fun η : genericPoints X ↦
    Spec.map (Scheme.Hom.residueFieldMap f η.1) ≫
      Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)) ⟨f η.1, hf η.2⟩

/-- `genericPointSpectrumCoproductMap f hf` is the coproduct descent of the residue-field
maps of `f` on generic points. -/
theorem genericPointSpectrumCoproductMap_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproductMap f hf =
      Sigma.desc fun η : genericPoints X ↦
        Spec.map (Scheme.Hom.residueFieldMap f η.1) ≫
          Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)) ⟨f η.1, hf η.2⟩ :=
  rfl

end AlgebraicGeometry.Scheme.Normalization
