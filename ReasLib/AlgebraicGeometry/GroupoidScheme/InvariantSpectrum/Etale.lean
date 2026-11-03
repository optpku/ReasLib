/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.RingHom.Etale
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.Morphism
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.Morphism

/-!
# Étale morphisms of invariant spectra

This module records étaleness and pullback properties of invariant spectra under étale
morphisms of affine groupoid schemes with finite locally free endpoint maps.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry.Scheme.PreRelation

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

namespace Hom

end Hom

end AlgebraicGeometry.GroupoidScheme
