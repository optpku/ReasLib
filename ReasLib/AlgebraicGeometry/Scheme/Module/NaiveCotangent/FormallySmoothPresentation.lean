/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Double
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth.NaiveCotangent

/-!
# Imports for formally smooth presentations of the naive cotangent complex

This module brings together two-term complexes, conormal sequences for
immersions, and the cotangent interfaces for immersions, composition, and
formally smooth morphisms. These are the ingredients of a presentation by
the conormal sheaf of an immersion into a formally smooth scheme and the
pullback of the ambient relative differentials.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
