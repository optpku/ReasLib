/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IndQuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.Lift
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Spectral
public import ReasLib.Topology.CompactOpen.Intersection
public import Mathlib.Topology.NhdsKer
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.Topology.CompactOpen.Difference
public import ReasLib.Topology.Category.TopCat.StableSubset

/-!
# Compact-open stages of ind-quasi-affine schemes

For a directed intersection of compact opens describing the image of a morphism
into an ind-quasi-affine scheme, each compact open can be regarded as an open
subscheme. The private lemmas and definitions here make this passage and show
that each resulting open subscheme is quasi-affine.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IsIndQuasiAffine

/-- A compact-open stage regarded as an ordinary open subscheme. -/
private def stageOpen
    {X : Scheme.{u}} [X.IsIndQuasiAffine]
    {S : Set (CompactOpens X)} (U : S) : X.Opens :=
  ⟨U.1, CompactOpens.isOpen U.1⟩

/-- Every compact-open subscheme of an ind-quasi-affine scheme is quasi-affine. -/
private theorem stageIsQuasiAffine
    {X E : Scheme.{u}} [X.IsIndQuasiAffine] (i : E ⟶ X)
    {S : Set (CompactOpens X)}
    (_hS : IsCompactOpenDirectedIntersection (Set.range i) S) (U : S) :
    (stageOpen (X := X) U).toScheme.IsQuasiAffine := by
  simpa using
    (AlgebraicGeometry.Scheme.IsIndQuasiAffine.quasiAffine_of_isCompact
      (X := X) (stageOpen (X := X) U) (CompactOpens.isCompact U.1))

end AlgebraicGeometry.Scheme.IsIndQuasiAffine
