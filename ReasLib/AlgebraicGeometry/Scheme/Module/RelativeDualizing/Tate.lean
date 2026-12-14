/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.CanonicalPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Flat

/-!
# Imports for the Tate comparison

This module brings together determinants of the naive cotangent complex
and pullback constructions for determinants of perfect complexes. It
re-exports the compatibility imports that place these constructions
alongside the trace section of the relative dualizing sheaf in the
syntomic setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace ActualTate

end ActualTate

namespace AlgebraicGeometry.Scheme.Hom.Tate

end AlgebraicGeometry.Scheme.Hom.Tate
