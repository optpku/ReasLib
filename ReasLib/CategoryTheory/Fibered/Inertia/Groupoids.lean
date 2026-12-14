/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Projection
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Object
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Objects.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Computations.Map
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Computations.TwoCell
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Computations.Functoriality
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Comparison.Composition
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsolutePseudofunctor
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Naturality
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.StrongTrans
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Map.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Naturality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Naturality.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Stable
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.RelativeDiagonal.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Comparison.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Inverse.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Inverse.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Equivalence.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Equivalence.Computations.Unit
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.FixedPseudoPullback.Equivalence.Computations.Counit

/-!
# Inertia of categories fibred in groupoids

Compatibility aggregate for the groupoid-fibred inertia API. The implementation is split by
responsibility into closure, object owners, absolute pseudofunctor and transformation APIs,
relative/square functoriality, and the fixed pseudo-pullback comparison.
-/

@[expose] public section
