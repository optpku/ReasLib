/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Differentials.Field
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Inversion
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials

/-!
# Smoothness of groupoid schemes

Smoothness criteria for the source and target maps of a groupoid scheme over the spectrum of
a field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- Groupoid inversion exchanges smoothness of the source and target maps. -/
theorem sourceSmooth_iff_targetSmooth {S : Scheme.{u}} (G : GroupoidScheme S) :
    Smooth G.s.left ↔ Smooth G.t.left := by
  letI : MorphismProperty.RespectsIso (@Smooth.{u}) := by
    rw [HasRingHomProperty.eq_affineLocally (@Smooth.{u})]
    exact affineLocally_respectsIso _
      (HasRingHomProperty.isLocal_ringHomProperty (@Smooth.{u})).respectsIso
  exact sourceProperty_iff_targetProperty G (@Smooth)

end AlgebraicGeometry.GroupoidScheme
