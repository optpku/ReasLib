/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.FiberIsoClassPresheaf.Criterion
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.CategoryOfElements
public import ReasLib.CategoryTheory.Fibered.Stack.Over
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.ExtendRestrict.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Presentation.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.Pullback
public import ReasLib.CategoryTheory.Fibered.Stack.Prestack
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Forgetful
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Local
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Pullback.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Pullback.Pseudofunctor.Action
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Pullback.Pseudofunctor.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Criterion
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Forgetful
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Forgetful
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Iso
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.Restriction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Closure
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Pseudofunctor.Action
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Pseudofunctor.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Pseudofunctor.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Pseudofunctor.Projections
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic.Cone
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Closure
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Action
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Action.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Projections.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Pseudofunctor.Projections.Naturality
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.Cover
public import ReasLib.CategoryTheory.Fibered.Pullback
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Stack
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.InGroupoids
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Over
public import ReasLib.CategoryTheory.Fibered.Stack.InheritedTopology.Composition
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Fibered.CategoryOver.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Existence
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.Stack.Over.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.Stack.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Setoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Sets.AbsoluteMaps
public import ReasLib.CategoryTheory.Fibered.Inertia.Stackification
public import ReasLib.CategoryTheory.Sites.Descent.Family.Refinement
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Discrete
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor.Action
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor.Projections
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Thin
public import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Faithful
public import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.TwoFibreProduct.Stackification
public import ReasLib.CategoryTheory.Fibered.Stack.Coverwise
public import ReasLib.CategoryTheory.Fibered.Stack.StronglyCartesianSubcategory
public import ReasLib.CategoryTheory.Fibered.Pushforward
public import ReasLib.CategoryTheory.Fibered.Pushforward.Cartesian
public import ReasLib.CategoryTheory.Fibered.Pushforward.Equivalence
public import ReasLib.CategoryTheory.Fibered.Pushforward.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.Fibered
public import ReasLib.CategoryTheory.Fibered.Pushforward.SourcePrecomposition
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit
public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Existence
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Stackification
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.Pullback
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.Cartesian.MapHom
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.Choice
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.Coherence
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.Comparison
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Pseudofunctor.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Local

/-!
# Stack infrastructure — aggregate

This module re-exports the complete stack hierarchy: basic stack condition, stacks in groupoids,
stacks in setoids/sets, prestacks, the bundled 2-categories, morphism API, pullback, inherited
topology, stackification, equivalence transfer, refinement independence, inverse-image existence
and comparison, and two-fibre products. Experimental descent-completion
construction data remain in their leaf module until they acquire a complete categorical owner.
-/
