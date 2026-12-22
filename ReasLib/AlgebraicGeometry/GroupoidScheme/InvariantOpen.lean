/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Point
public import ReasLib.Topology.CompactOpen.Neighborhood
import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Structure
import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback
import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.ConstructibleTopology
import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation

/-!
# Invariant open neighborhoods in groupoid schemes

This module constructs invariant open neighborhoods of compact open subsets under suitable
quasi-compactness, flatness, and separation hypotheses.
-/

@[expose] public section

open TopologicalSpace
open Topology
open CategoryTheory
open CategoryTheory.Over

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The saturation `t(s⁻¹(U))` of an open subset is stable under generalization. -/
private theorem imagePreimage_stableUnderGeneralization {S : Scheme.{u}}
    (G : GroupoidScheme S) [Flat G.t.left] (U : Opens G.U.left) :
    StableUnderGeneralization (G.t.left '' (G.s.left ⁻¹' (U : Set G.U.left))) := by
  -- Proof comment: openness gives generalization stability on `U`, and flatness makes `t`
  -- a generalizing map, so the saturation inherits that stability.
  have ht_gen : GeneralizingMap G.t.left := Flat.generalizingMap G.t.left
  simpa using
    ((U.isOpen.stableUnderGeneralization).preimage G.s.left.continuous).image ht_gen

/-- When the target map is open, the canonical saturation `t(s⁻¹(W))` is represented by a
compact open subset. -/
private theorem invariantImagePreimage_isCompactOpen {S : Scheme.{u}}
    (G : GroupoidScheme S) [QuasiCompact G.s.left] (h_t : IsOpenMap G.t.left)
    (W : CompactOpens G.U.left) :
    ∃ W' : CompactOpens G.U.left,
      W'.toOpens = h_t.functor.obj (G.s.left ⁻¹ᵁ W.toOpens) := by
  let Eopen : Opens G.U.left := h_t.functor.obj (G.s.left ⁻¹ᵁ W.toOpens)
  have hCompact : IsCompact (Eopen : Set G.U.left) := by
    -- Proof comment: the open saturation is the continuous image of the compact preimage
    -- `s⁻¹(W)`, hence compact.
    have hs : IsCompact (G.s.left ⁻¹ᵁ W.toOpens : Set G.R.left) :=
      G.s.left.isCompact_preimage W.isCompact
    simpa [Eopen, IsOpenMap.coe_functor_obj, TopologicalSpace.Opens.map_coe] using
      hs.image G.t.left.continuous
  let W' : CompactOpens G.U.left := ⟨⟨(Eopen : Set G.U.left), hCompact⟩, Eopen.isOpen⟩
  exact ⟨W', rfl⟩

end AlgebraicGeometry.GroupoidScheme
