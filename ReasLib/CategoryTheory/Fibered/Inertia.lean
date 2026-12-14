/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.RelativeDiagonal.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Inverse.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Inverse.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Unit.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Unit.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Counit.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Counit.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Equivalence.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Equivalence.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Faithful
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids
public import ReasLib.CategoryTheory.Fibered.Inertia.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fiberedness.Relative
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fiberedness.Based
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fiberedness.FiberedCategory
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.RelativeDiagonal.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Comparison.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Inverse.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Inverse.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Equivalence.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Equivalence.Computations.Unit
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fixed.Equivalence.Computations.Counit
public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Closure.Projection
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Closure.Object
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Objects.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsolutePseudofunctor
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Computations.Map
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Computations.TwoCell
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Computations.Functoriality
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.Functoriality.Comparison.Composition
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.Maps.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.Naturality
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.StrongTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.AbsoluteTransformations.StrongTrans.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Sets.RelativeFunctoriality
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Routes.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Routes.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Comparison
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Bilimit.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Bilimit.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Stackification

/-!
# Inertia of categories fibred over a base

Comprehensive aggregate for the reusable inertia library. The individual roots remain the
preferred imports for focused development: `Based` and `ToInertia` own the neutral fixed-base
maps, `Functoriality` owns `1`/`2`-cell and pseudofunctor actions, `DiagonalComparison` and `Square`
own comparison and bilimit data, while `Cartesian`, `Groupoids`, `Setoids`, and `Sets` provide
property-selected closures. This file owns no additional mathematical data or compatibility alias.
-/
