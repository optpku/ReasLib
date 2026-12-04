/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Flat

/-!
# Pullback of cotangent determinants and relative dualizing sheaves

This module collects determinant lines for the naive cotangent complex, its base-change
interfaces, and trace constructions for relative dualizing modules. It also exports the
flatness and local finite presentation of syntomic morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom.Tate

open PerfectDerived.TorNegOneZero

namespace DualizingPullback

end DualizingPullback

end Scheme.Hom.Tate
end AlgebraicGeometry
