/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental groups of covering spaces

The action on a fiber identifies the image of the fundamental group of the
total space with a point stabilizer. Path connectedness is needed only for
transitivity and the index formula.
-/

public section

noncomputable section

namespace IsCoveringMap

universe u v

variable {X' : Type u} {X : Type v} [TopologicalSpace X'] [TopologicalSpace X]
  {p : X' → X}

/-- A covering induces an injection on fundamental groups at every basepoint. -/
theorem fundamentalGroup_map_injective (hp : IsCoveringMap p) (e : X') :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) := by
  intro γ δ h
  apply congrArg FundamentalGroup.fromPath
  exact hp.injective_path_homotopic_map e e (congrArg FundamentalGroup.toPath h)

/-- The stabilizer of a point in the fiber consists of the loops that lift to loops. -/
theorem fundamentalGroup_stabilizer_eq_range (hp : IsCoveringMap p) (e : X') :
    @MulAction.stabilizer (FundamentalGroup X (p e)) (p ⁻¹' {p e}) inferInstance
        (hp.fundamentalGroupMulAction (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e}) =
      (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range := by
  ext γ
  change hp.monodromy γ.toPath (⟨e, rfl⟩ : p ⁻¹' {p e}) = ⟨e, rfl⟩ ↔ _
  constructor
  · intro h
    refine ⟨FundamentalGroup.fromPath ((hp.liftPathQuotient γ.toPath (⟨e, rfl⟩ : p ⁻¹' {p e})).cast
      rfl congr($h.symm)), ?_⟩
    apply congrArg FundamentalGroup.fromPath
    change
      (((hp.liftPathQuotient γ.toPath (⟨e, rfl⟩ : p ⁻¹' {p e})).cast
        rfl congr($h.symm)).map ⟨p, hp.continuous⟩) = γ.toPath
    rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient]
    exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq _ _).trans
      (Path.Homotopic.Quotient.cast_heq _ _))
  · rintro ⟨Γ, hΓ⟩
    apply hp.monodromy_eq_of_map_eq (FundamentalGroup.toPath Γ)
    have hmap : (FundamentalGroup.toPath Γ).map ⟨p, hp.continuous⟩ = γ.toPath :=
      congrArg FundamentalGroup.toPath hΓ
    simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using hmap

theorem monodromy_eq_iff_mem_range (hp : IsCoveringMap p) (e : X')
    (γ : FundamentalGroup X (p e)) :
    hp.monodromy γ.toPath (⟨e, rfl⟩ : p ⁻¹' {p e}) = ⟨e, rfl⟩ ↔
      γ ∈ (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range := by
  rw [← hp.fundamentalGroup_stabilizer_eq_range e]
  rfl

theorem liftPath_one_eq_iff_mem_range (hp : IsCoveringMap p) (e : X')
    (γ : Path (p e) (p e)) :
    hp.liftPath γ e γ.source 1 = e ↔
      FundamentalGroup.fromPath ⟦γ⟧ ∈
        (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range := by
  have h := hp.monodromy_eq_iff_mem_range e (FundamentalGroup.fromPath ⟦γ⟧)
  constructor
  · intro hend
    apply h.mp
    exact Subtype.ext hend
  · intro hrange
    exact congrArg Subtype.val (h.mpr hrange)

theorem fundamentalGroupMulAction_isPretransitive [PathConnectedSpace X']
    (hp : IsCoveringMap p) (x : X) :
    let _ := hp.fundamentalGroupMulAction x
    MulAction.IsPretransitive (FundamentalGroup X x) (p ⁻¹' {x}) := by
  let _ := hp.fundamentalGroupMulAction x
  constructor
  intro e₀ e₁
  let Γ : Path.Homotopic.Quotient (e₀ : X') e₁ :=
    .mk (PathConnectedSpace.somePath (e₀ : X') e₁)
  let γ : FundamentalGroup X x :=
    FundamentalGroup.fromPath ((Γ.map ⟨p, hp.continuous⟩).cast e₀.2.symm e₁.2.symm)
  refine ⟨γ, ?_⟩
  change hp.monodromy γ.toPath e₀ = e₁
  apply hp.monodromy_eq_of_map_eq Γ
  change Γ.map ⟨p, hp.continuous⟩ =
    ((Γ.map ⟨p, hp.continuous⟩).cast e₀.2.symm e₁.2.symm).cast e₀.2 e₁.2
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq e₀.2 e₁.2).trans
    (Path.Homotopic.Quotient.cast_heq e₀.2.symm e₁.2.symm)).symm

/-- The degree of a connected covering is the index of the image subgroup. -/
theorem card_fiber_eq_index [PathConnectedSpace X'] (hp : IsCoveringMap p) (e : X') :
    Nat.card (p ⁻¹' {p e}) =
      (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.index := by
  let _ := hp.fundamentalGroupMulAction (p e)
  let _ : MulAction.IsPretransitive (FundamentalGroup X (p e)) (p ⁻¹' {p e}) :=
    hp.fundamentalGroupMulAction_isPretransitive (p e)
  rw [← hp.fundamentalGroup_stabilizer_eq_range e]
  exact (MulAction.index_stabilizer_of_transitive (FundamentalGroup X (p e))
    (⟨e, rfl⟩ : p ⁻¹' {p e})).symm

end IsCoveringMap

end
