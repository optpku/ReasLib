/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.AffineComparison.Derived
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# The naive cotangent complex and finite presentation

This module collects the affine comparison tools for the naive cotangent complex and the
theory of morphisms locally of finite presentation. It also re-exports the quasi-coherence
predicate for sheaves of modules and the machinery for extending cochain complexes along
embeddings of their index shapes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
