/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# The profinite étale fundamental group

For a connected scheme with a geometric point valued in an algebraically
closed field, `profiniteFundamentalGroup` packages the automorphism group of
the finite étale fibre functor at that point, with its canonical topology, as
an object of `ProfiniteGrp`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The profinite fundamental group of a connected scheme at a geometric point is
the automorphism group of its finite étale fiber functor, equipped with the
canonical profinite topology. -/
noncomputable def profiniteFundamentalGroup {X : Scheme.{u}} [ConnectedSpace X]
    {K : Type u} [Field K] [IsAlgClosed K] (point : Spec (.of K) ⟶ X) :
    ProfiniteGrp.{u + 1} :=
  ProfiniteGrp.of (Scheme.fundamentalGroup point)

end AlgebraicGeometry.Scheme
