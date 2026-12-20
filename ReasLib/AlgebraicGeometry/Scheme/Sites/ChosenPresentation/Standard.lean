/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Standard restrictions of chosen big sites

This module restricts a chosen presentation of the big fppf site to each of
the five standard scheme precoverages while retaining its carrier and seed
schemes.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

namespace StandardTopology

/-- The canonical scheme precoverage associated to a standard topology. -/
def precoverage (τ : StandardTopology) : Precoverage Scheme.{u} :=
  match τ with
  | .zariski => Scheme.zariskiPrecoverage
  | .etale => Scheme.etalePrecoverage
  | .smooth => Scheme.bigSmoothPrecoverage
  | .syntomic => Scheme.bigSyntomicPrecoverage
  | .fppf => Scheme.fppfPrecoverage

/-- Every standard scheme precoverage is contained in the fppf precoverage. -/
theorem precoverage_le_fppfPrecoverage (τ : StandardTopology) :
    τ.precoverage ≤ Scheme.fppfPrecoverage := by
  cases τ with
  | zariski => exact Scheme.zariskiPrecoverage_le_fppfPrecoverage
  | etale | smooth =>
      apply Scheme.precoverage_mono
      intro S T f hf
      letI := hf
      exact ⟨⟨fun {_} hU {_} hV e => (f.smooth_appLE hU hV e).flat⟩,
        ⟨fun {_} hU {_} hV e => (f.smooth_appLE hU hV e).finitePresentation⟩⟩
  | syntomic =>
      apply Scheme.precoverage_mono
      intro S T f hf
      constructor
      · show Flat f
        apply (HasRingHomProperty.iff_exists_appLE (P := @Flat)
          (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
            RingHom.Flat.holdsForLocalizationAway).left).mpr
        intro x
        obtain ⟨U, hx, V, e, h⟩ := hf.property x
        exact ⟨V, U, hx, e, h.1⟩
      · show LocallyOfFinitePresentation f
        apply (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
          (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
            RingHom.finitePresentation_holdsForLocalizationAway).left).mpr
        intro x
        obtain ⟨U, hx, V, e, h⟩ := hf.property x
        exact ⟨V, U, hx, e, h.2.1⟩
  | fppf => exact le_rfl

end StandardTopology

namespace ChosenBigSite

end ChosenBigSite

end AlgebraicGeometry
