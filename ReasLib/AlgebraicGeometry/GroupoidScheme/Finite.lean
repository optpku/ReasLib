/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteType.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Order.Preorder.Finite

/-!
# Orbits of groupoid schemes with finite structure maps

The orbit of a point in the object scheme is the image under the target map
of the fiber of the source map over that point. A finite source map gives
finite orbits, and composition of arrow points gives transitivity of orbit
membership.

When both the source and target maps are finite, distinct points in an orbit
are incomparable in the specialization order. The proof lifts a specialization
along the closed source map and uses discreteness of the target fibers to
obtain a strict specialization within the finite orbit, contradicting
minimality of the chosen point.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.GroupoidScheme

/-- The orbit of a point under a groupoid scheme with finite source map is finite. -/
lemma finite_orbit {S : Scheme.{u}} (G : GroupoidScheme S) [IsFinite G.s.left]
    (u : G.U.left) :
    (G.t.left '' (G.s.left ⁻¹' ({u} : Set G.U.left))).Finite := by
  exact (G.s.left.finite_preimage_singleton u).image G.t.left

/-- Composing two composable arrow-points keeps the later target in the orbit of the initial
source. -/
lemma mem_orbit_of_composable_points {S : Scheme.{u}} (G : GroupoidScheme S)
    {u v w : G.U.left} {r r' : G.R.left} (hs : G.s.left r = u)
    (ht : G.t.left r = v) (hs' : G.s.left r' = v) (ht' : G.t.left r' = w) :
    w ∈ G.t.left '' (G.s.left ⁻¹' ({u} : Set G.U.left)) := by
  obtain ⟨z, hzfst, hzsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback r' r (hs'.trans ht.symm)
  let e := CategoryTheory.Limits.PreservesPullback.iso (CategoryTheory.Over.forget S) G.s G.t
  let z' : (pullback G.s G.t).left := e.inv z
  have hzfst' : Over.Hom.left (pullback.fst G.s G.t) z' = r' := by
    have hzfst'' :=
      congr($(CategoryTheory.Limits.PreservesPullback.iso_inv_fst
        (CategoryTheory.Over.forget S) G.s G.t) z)
    change Over.Hom.left (pullback.fst G.s G.t) z' = pullback.fst G.s.left G.t.left z at hzfst''
    exact hzfst''.trans hzfst
  have hzsnd' : Over.Hom.left (pullback.snd G.s G.t) z' = r := by
    have hzsnd'' :=
      congr($(CategoryTheory.Limits.PreservesPullback.iso_inv_snd
        (CategoryTheory.Over.forget S) G.s G.t) z)
    change Over.Hom.left (pullback.snd G.s G.t) z' = pullback.snd G.s.left G.t.left z at hzsnd''
    exact hzsnd''.trans hzsnd
  refine ⟨G.c.left z', ?_, ?_⟩
  · have hsource := congrArg Over.Hom.left G.comp_source
    have hs_comp : G.s.left (G.c.left z') = u := by
      have hsource' := congr($(hsource) z')
      change G.s.left (G.c.left z') =
        G.s.left (Over.Hom.left (pullback.snd G.s G.t) z') at hsource'
      calc
        G.s.left (G.c.left z') =
            G.s.left (Over.Hom.left (pullback.snd G.s G.t) z') := hsource'
        _ = G.s.left r := by rw [hzsnd']
        _ = u := hs
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hs_comp
  · have htarget := congrArg Over.Hom.left G.comp_target
    have htarget' := congr($(htarget) z')
    change G.t.left (G.c.left z') =
      G.t.left (Over.Hom.left (pullback.fst G.s G.t) z') at htarget'
    calc
      G.t.left (G.c.left z') =
          G.t.left (Over.Hom.left (pullback.fst G.s G.t) z') := htarget'
      _ = G.t.left r' := by rw [hzfst']
      _ = w := ht'

/-- Distinct points in the same orbit of a groupoid scheme with finite source and target maps
do not specialize from the first point to the second. -/
theorem not_specializes_of_mem_orbit {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFinite G.s.left] [IsFinite G.t.left] {u u' : G.U.left}
    (h_ne : u ≠ u') (h_orbit : u' ∈ G.t.left '' (G.s.left ⁻¹' {u})) :
    ¬ u ⤳ u' := by
  classical
  intro huu'
  let strictOrbit : Set G.U.left :=
    {v | v ∈ G.t.left '' (G.s.left ⁻¹' ({u} : Set G.U.left)) ∧ u ⤳ v ∧ v ≠ u}
  have hfinite : strictOrbit.Finite := by
    refine (G.finite_orbit u).subset ?_
    intro v hv
    exact hv.1
  have hu'_mem : u' ∈ strictOrbit := ⟨h_orbit, huu', h_ne.symm⟩
  obtain ⟨v, hvmin⟩ := hfinite.exists_minimal ⟨u', hu'_mem⟩
  rcases hvmin.prop with ⟨hv_orbit, huv, hv_ne⟩
  rcases hv_orbit with ⟨r, hr_mem, ht⟩
  have hs : G.s.left r = u := by
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hr_mem
  have hsSpecializing : SpecializingMap G.s.left := G.s.left.isClosedMap.specializingMap
  have huv_lift : flip (fun x y : G.U.left ↦ x ⤳ y) v (G.s.left r) := by
    change G.s.left r ⤳ v
    simpa [hs] using huv
  rcases hsSpecializing (a := r) (b := v) huv_lift with ⟨r', hrr', hs'⟩
  let w : G.U.left := G.t.left r'
  have hw_orbit : w ∈ G.t.left '' (G.s.left ⁻¹' ({u} : Set G.U.left)) :=
    G.mem_orbit_of_composable_points hs ht hs' rfl
  have hvw : v ⤳ w := by
    simpa [ht, w] using hrr'.map G.t.left.continuous
  have huw : u ⤳ w := huv.trans hvw
  have hw_ne : w ≠ u := by
    intro hwu
    have hvu' : v ⤳ u := by simpa [hwu] using hvw
    exact hv_ne (huv.antisymm hvu').eq.symm
  have hwv_ne : w ≠ v := by
    intro hwv
    have htarget : G.t.left r = G.t.left r' := by
      simpa [ht, w, hwv]
    have hrr'_eq : r = r' := by
      exact (G.t.left.isDiscrete_preimage_singleton (G.t.left r)).eq_of_specializes hrr'
        (by simp)
        (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using htarget.symm)
    exact hv_ne <| by
      simpa [hs, hs'] using (congrArg G.s.left hrr'_eq).symm
  have hw_mem : w ∈ strictOrbit := ⟨hw_orbit, huw, hw_ne⟩
  have hw_lt : w < v := by
    refine lt_of_le_not_ge hvw ?_
    intro hvw'
    exact hwv_ne (hvw.antisymm hvw').eq.symm
  exact hvmin.not_lt hw_mem hw_lt

/-- If a groupoid arrow has source `u` and target `u'`, then distinctness of the endpoints
prevents `u` from specializing to `u'` when both structure maps are finite. -/
theorem not_specializes_of_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFinite G.s.left] [IsFinite G.t.left] {u u' : G.U.left} (h_ne : u ≠ u')
    (r : G.R.left) (hs : G.s.left r = u) (ht : G.t.left r = u') :
    ¬ u ⤳ u' := by
  apply G.not_specializes_of_mem_orbit h_ne
  exact ⟨r, by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hs, ht⟩

end AlgebraicGeometry.GroupoidScheme
