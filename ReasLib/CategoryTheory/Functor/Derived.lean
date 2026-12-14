/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedAbove
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedBelow
public import ReasLib.CategoryTheory.Functor.Derived.Composition
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.IdentityDenominator
public import Mathlib.CategoryTheory.Triangulated.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Denominator
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.PointwiseValue
public import ReasLib.CategoryTheory.Functor.Derived.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Left
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Iso.Left
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Iso.Right
public import ReasLib.CategoryTheory.Functor.Derived.Pointwise
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total.Naturality.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total.Naturality.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Bounds
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Inverted
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Construction
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Triangle.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Iso
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Inverted
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Retracts
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded.Global
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective.Bounded.Global
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Shift
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Replacement
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Domain
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Retracts
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Shift
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.RightDerived
public import ReasLib.CategoryTheory.Functor.Derived.SpectralSequence
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.Transformation
public import ReasLib.CategoryTheory.Functor.Derived.UpperResolution

/-!
# Derived-Functor API

Convenience import for generic, K-injective, and K-projective pointwise derived-functor statements. Import a
narrow leaf when only denominator inversion, concrete values, cohomological bounds, value
triangles, shift transport, computation conditions, exact-functor specialization,
replacement-to-total-derived comparisons, good-subset criteria, their weak pointwise-existence
domain, stronger essential-constancy domain, or their existence criterion is required.
Bounded-above acyclic classes and their upper-resolution globalization are available through
their dedicated leaves. Bounded-below right-derived spectral-sequence realizations are available
through `ReasLib.CategoryTheory.Functor.Derived.SpectralSequence`.
-/
