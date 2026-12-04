/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Polynomial.MonicDegreeEq
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.AdjoinRoot
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.AffineForms
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Trace

/-!
# Imports for the trace on affine differential forms

This module brings together the trace and affine de Rham interfaces with
syntomic algebras presented by adjoining a root. It also reexports monic
polynomials of a prescribed degree for these presentations.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials.TraceRule.Affine

end AlgebraicGeometry.Scheme.RelativeDifferentials.TraceRule.Affine
