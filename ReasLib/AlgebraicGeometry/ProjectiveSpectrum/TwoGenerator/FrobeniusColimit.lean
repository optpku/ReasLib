/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.TwoGenerator.AlmostBlowup
public import ReasLib.AlgebraicGeometry.Scheme.AlmostBlowup.Square
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Colimit.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Characteristic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Frobenius-colimit comparison for a two-generator projective spectrum

This module constructs the canonical restriction square on finite locally free modules over
Frobenius-colimit structure sheaves for the two-generator almost blowup square.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.TwoGeneratorProj

namespace FrobeniusColimit

open AlgebraicGeometry.Scheme.FrobeniusColimit

end FrobeniusColimit

end AlgebraicGeometry.TwoGeneratorProj
