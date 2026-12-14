/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Transport
public import ReasLib.AlgebraicGeometry.RelativeCycle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian

/-!
# Relative cycles and scheme reduction

This module re-exports base change and functoriality for relative cycles
alongside the theory of thickenings. It also exports the scheme reduction
functor, the universal homeomorphism from a scheme's reduction, and
normalization results for locally Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

end AlgebraicGeometry.RelativeCycle
