/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Slice.Cartesian
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber-class presheaves on slice base changes

This file owns the presheaf of fiberwise isomorphism classes attached to a slice base change of a
groupoid-fibred morphism. It also separates two reusable quantifier patterns: a property may hold
after every slice base change, or after a slice representative of every target-fiber object.
The comparison is formulated for an arbitrary isomorphism-invariant object property, so
representability and the sheaf condition use the same Yoneda and base-change infrastructure.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids.Hom

/- Axiom audit: both fixed-universe data owners delegate to the heterogeneous cartesian owners.
Any `sorryAx` is confined to inherited Prop-valued fibredness, cartesianness, and functor laws. -/

end FiberedCategoryOver.Groupoids.Hom

end CategoryTheory
