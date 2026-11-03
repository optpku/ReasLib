/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.Comparison.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia

/-!
# The stabilizer-preserving locus

For a representable unramified morphism with proper target inertia, the locus
where automorphism groups are preserved is open, and the inertia comparison
over its corresponding open substack is an equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.Inertia
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.automorphismGroup

end AlgebraicGeometry.AlgebraicStack.automorphismGroup

namespace AlgebraicGeometry.AlgebraicStack.Inertia

end AlgebraicGeometry.AlgebraicStack.Inertia
