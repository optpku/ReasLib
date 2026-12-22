/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Comparison
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Point
public import ReasLib.Topology.CompactOpen.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.Topology.Maps.ClosedQuotient

/-!
# Integral descent of invariant affine opens

This module descends invariant affine opens along integral morphisms whose images meet every
orbit of a groupoid scheme.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The pullback-source map is surjective when the image of the object morphism meets every
orbit. -/
lemma targetPullbackSource_surjective {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U)
    (h_meets : ∀ u : G.U.left, ∃ v : U'.left,
      g.left v ∈ G.t.left '' (G.s.left ⁻¹' {u})) :
    Function.Surjective ((Limits.pullback.snd g G.t ≫ G.s).left) := by
  intro u
  rcases h_meets u with ⟨v, r, hr_mem, htr⟩
  obtain ⟨x, hfst, hsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := G.t.left) v r htr.symm
  let e := CategoryTheory.Limits.PreservesPullback.iso (CategoryTheory.Over.forget S) g G.t
  let x' : (Limits.pullback g G.t).left := e.inv x
  have hfst' : Over.Hom.left (Limits.pullback.fst g G.t) x' = v := by
    have hfst'' :=
      congr($(CategoryTheory.Limits.PreservesPullback.iso_inv_fst
        (CategoryTheory.Over.forget S) g G.t) x)
    change Over.Hom.left (Limits.pullback.fst g G.t) x' =
      Limits.pullback.fst g.left G.t.left x at hfst''
    exact hfst''.trans hfst
  have hsnd' : Over.Hom.left (Limits.pullback.snd g G.t) x' = r := by
    have hsnd'' :=
      congr($(CategoryTheory.Limits.PreservesPullback.iso_inv_snd
        (CategoryTheory.Over.forget S) g G.t) x)
    change Over.Hom.left (Limits.pullback.snd g G.t) x' =
      Limits.pullback.snd g.left G.t.left x at hsnd''
    exact hsnd''.trans hsnd
  refine ⟨x', ?_⟩
  change G.s.left (Over.Hom.left (Limits.pullback.snd g G.t) x') = u
  calc
    G.s.left (Over.Hom.left (Limits.pullback.snd g G.t) x') = G.s.left r := by rw [hsnd']
    _ = u := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using hr_mem

/-- The canonical saturation of an open is open when its pullback is the corresponding open
preimage and every orbit meets the object morphism. -/
lemma canonicalSaturation_isOpen {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) [IsIntegralHom G.s.left] [IsIntegralHom G.t.left]
    [IsIntegralHom g.left] (W' : Scheme.Opens U'.left)
    (h_meets : ∀ u : G.U.left, ∃ v : U'.left,
      g.left v ∈ G.t.left '' (G.s.left ⁻¹' {u}))
    (h_preimage :
      (Limits.pullback.snd g G.t ≫ G.s).left ⁻¹'
          (G.t.left '' (G.s.left ⁻¹' (g.left '' (W' : Set U'.left)))) =
        (Limits.pullback.fst g G.t).left ⁻¹' (W' : Set U'.left)) :
    IsOpen (G.t.left '' (G.s.left ⁻¹' (g.left '' (W' : Set U'.left)))) := by
  let h : (Limits.pullback g G.t).left ⟶ G.U.left := (Limits.pullback.snd g G.t ≫ G.s).left
  let pr0 : (Limits.pullback g G.t).left ⟶ U'.left := (Limits.pullback.fst g G.t).left
  let snd : (Limits.pullback g G.t).left ⟶ G.R.left := (Limits.pullback.snd g G.t).left
  -- Local instance justification (proof-local temporary data): the orbit-cover hypothesis
  -- supplies surjectivity for the closed-quotient criterion.
  let _ : Surjective h := by
    exact ⟨targetPullbackSource_surjective G g h_meets⟩
  -- Local instance justification (proof-local temporary data): the lower pullback projection
  -- is integral, so the pullback-source morphism is universally closed.
  let _ : IsIntegralHom snd := by
    change IsIntegralHom (Over.Hom.left (Limits.pullback.snd g G.t))
    rw [← Over.forget_map, ← CategoryTheory.Limits.PreservesPullback.iso_hom_snd]
    exact (CategoryTheory.MorphismProperty.cancel_left_of_respectsIso
      (P := @IsIntegralHom) (Limits.PreservesPullback.iso (Over.forget S) g G.t).hom
      (Limits.pullback.snd g.left G.t.left)).mpr
        (CategoryTheory.MorphismProperty.pullback_snd (P := @IsIntegralHom)
          g.left G.t.left inferInstance)
  -- Local instance justification (proof-local temporary data): integrality is closed under
  -- composition with the source morphism.
  let _ : IsIntegralHom h := by
    change IsIntegralHom (snd ≫ G.s.left)
    infer_instance
  have h_closed_quotient : IsClosedQuotientMap h := by
    refine ⟨Scheme.Hom.surjective h, Scheme.Hom.continuous h, Scheme.Hom.isClosedMap h⟩
  have h_pullback_open :
      IsOpen
        ((Limits.pullback.snd g G.t ≫ G.s).left ⁻¹'
          (G.t.left '' (G.s.left ⁻¹' (g.left '' (W' : Set U'.left))))) := by
    rw [h_preimage]
    exact W'.2.preimage (Scheme.Hom.continuous pr0)
  exact (h_closed_quotient.isOpen_iff_preimage
      (T := G.t.left '' (G.s.left ⁻¹' (g.left '' (W' : Set U'.left))))).2 h_pullback_open

end AlgebraicGeometry.GroupoidScheme
