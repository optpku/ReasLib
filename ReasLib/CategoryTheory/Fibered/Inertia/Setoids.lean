/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Closure
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Objects.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Computations.Map
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Computations.TwoCell
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Computations.Functoriality
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Functoriality.Comparison.Composition
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsolutePseudofunctor
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.Maps
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.Naturality
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.StrongTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.StrongTrans.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.RelativeFunctoriality.Map
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.RelativeFunctoriality.Naturality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.RelativeFunctoriality.Naturality.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.RelativeFunctoriality.Stable
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.GroupoidCompatibility

/-!
# Inertia of categories fibred in setoids

Compatibility aggregate for the setoid-fibred inertia API. The implementation
is separated into closure facts, bundled object owners, absolute pseudofunctor
and strong-transformation APIs, relative-inertia functoriality, local hom
actions, and compatibility with the encompassing groupoid owner.

Import a leaf module when only one responsibility is required; this aggregate
remains the stable comprehensive entry point for existing users.
-/

@[expose] public section
