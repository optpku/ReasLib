/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Partial infima over compact factors

For a lower semicontinuous extended-real-valued function on a product, taking the
infimum over a nonempty compact right factor gives a lower semicontinuous function
on the left factor. Every fiber attains its infimum. Attainment identifies the
new epigraph with the projection of a closed set along the compact factor.
-/

public section

namespace ReasLib.Topology.Semicontinuity

universe u v

/-- Partial infimum of an extended-real-valued function over the right factor. -/
noncomputable def compactRightInfimum {X : Type u} {Y : Type v}
    (φ : X × Y → EReal) : X → EReal :=
  fun x ↦ sInf (Set.range fun y : Y ↦ φ (x, y))

private theorem compactRightInfimum_eq_of_isMinOn {X : Type u} {Y : Type v}
    {φ : X × Y → EReal} {x : X} {y : Y}
    (hy : IsMinOn (fun y' : Y ↦ φ (x, y')) Set.univ y) :
    compactRightInfimum φ x = φ (x, y) := by
  rw [isMinOn_iff] at hy
  have hglb : IsGLB (Set.range fun y' : Y ↦ φ (x, y')) (φ (x, y)) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases hz with ⟨z, rfl⟩
      exact hy z (by simp)
    · intro b hb
      exact hb ⟨y, rfl⟩
  simpa [compactRightInfimum] using (hglb.unique (isGLB_sInf _)).symm

private lemma fiber_exists_isMinOn {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] {φ : X × Y → EReal} (hφ : LowerSemicontinuous φ) :
    ∀ x : X, ∃ y : Y, IsMinOn (fun y' : Y ↦ φ (x, y')) Set.univ y := by
  intro x
  have hfiber : LowerSemicontinuous (fun y : Y ↦ φ (x, y)) := by
    simpa [Function.comp_def] using hφ.comp (by
      continuity : Continuous fun y : Y ↦ (x, y))
  obtain ⟨y, -, hy⟩ :=
    (hfiber.lowerSemicontinuousOn Set.univ).exists_isMinOn Set.univ_nonempty isCompact_univ
  exact ⟨y, hy⟩

private lemma compactRightInfimum_epigraph_eq_image_fst {X : Type u} {Y : Type v}
    {φ : X × Y → EReal}
    (hmin : ∀ x : X, ∃ y : Y, IsMinOn (fun y' : Y ↦ φ (x, y')) Set.univ y) :
    {p : X × EReal | compactRightInfimum φ p.1 ≤ p.2} =
      Prod.fst '' {q : (X × EReal) × Y | φ (q.1.1, q.2) ≤ q.1.2} := by
  ext p
  constructor
  · intro hp
    obtain ⟨y, hy⟩ := hmin p.1
    refine ⟨(p, y), ?_, rfl⟩
    simpa [compactRightInfimum_eq_of_isMinOn hy] using hp
  · rintro ⟨q, hq, rfl⟩
    rcases q with ⟨⟨x, t⟩, y⟩
    have hy : φ (x, y) ∈ Set.range fun y' : Y ↦ φ (x, y') := ⟨y, rfl⟩
    exact le_trans (sInf_le hy) hq

private lemma isClosed_epigraph_compactRightInfimum {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] {φ : X × Y → EReal} (hφ : LowerSemicontinuous φ) :
    IsClosed {p : X × EReal | compactRightInfimum φ p.1 ≤ p.2} := by
  let e : ((X × EReal) × Y) → (X × Y) × EReal := fun q ↦ ((q.1.1, q.2), q.1.2)
  have he : Continuous e := by
    fun_prop
  have hclosedFiberEpigraph : IsClosed {q : (X × EReal) × Y | φ (q.1.1, q.2) ≤ q.1.2} := by
    simpa [e] using
      (LowerSemicontinuous.isClosed_epigraph hφ).preimage he
  have hmin : ∀ x : X, ∃ y : Y, IsMinOn (fun y' : Y ↦ φ (x, y')) Set.univ y :=
    fiber_exists_isMinOn hφ
  rw [compactRightInfimum_epigraph_eq_image_fst hmin]
  exact isClosedMap_fst_of_compactSpace _ hclosedFiberEpigraph

/-- For a lower-semicontinuous function on a product with a nonempty compact factor,
the partial infimum is lower semicontinuous and every fiber attains its minimum. -/
theorem lowerSemicontinuous_compactRightInfimum_and_exists_isMinOn
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] {φ : X × Y → EReal}
    (hφ : LowerSemicontinuous φ) :
    LowerSemicontinuous (fun x ↦ sInf (Set.range fun y : Y ↦ φ (x, y))) ∧
      ∀ x : X, ∃ y : Y, IsMinOn (fun y' : Y ↦ φ (x, y')) Set.univ y := by
  have hmin : ∀ x : X, ∃ y : Y, IsMinOn (fun y' : Y ↦ φ (x, y')) Set.univ y :=
    fiber_exists_isMinOn hφ
  refine ⟨?_, hmin⟩
  change LowerSemicontinuous (compactRightInfimum φ)
  rw [lowerSemicontinuous_iff_isClosed_epigraph]
  exact isClosed_epigraph_compactRightInfimum hφ

end ReasLib.Topology.Semicontinuity
