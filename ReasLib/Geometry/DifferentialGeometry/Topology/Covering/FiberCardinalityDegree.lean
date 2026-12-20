/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.Set.Card

noncomputable section

namespace DifferentialGeometry.Topology.Covering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

private noncomputable def fiberMapToLoops (hp : IsCoveringMap p) [PathConnectedSpace E]
    {x : X} {e : E} (he : p e = x) (e' : E) (he' : p e' = x) : Path.Homotopic.Quotient x x :=
  ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e e')).map
    ⟨p, hp.continuous⟩).cast he.symm he'.symm

private theorem monodromy_fiberMapToLoops (hp : IsCoveringMap p)
    [PathConnectedSpace E] {x : X} {e : E} (he : p e = x) (e' : E) (he' : p e' = x) :
    hp.monodromy (fiberMapToLoops hp he e' he') ⟨e, he⟩ = ⟨e', he'⟩ := by
  have hcast : (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e e')).map
      ⟨p, hp.continuous⟩ =
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e e')).map
        ⟨p, hp.continuous⟩).cast he.symm he'.symm).cast he he' := by
    rw [Path.Homotopic.Quotient.cast_cast]
    exact (eq_of_heq (Path.Homotopic.Quotient.cast_heq _ _)).symm
  refine hp.monodromy_eq_of_map_eq
    (Γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e e')) ?_
  simpa only [fiberMapToLoops] using hcast

private theorem fiberMapToLoops_eq_of_monodromy_eq (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] {x : X} {e : E} (he : p e = x) (γ : Path.Homotopic.Quotient x x)
    (y : p ⁻¹' {x}) (h : hp.monodromy γ ⟨e, he⟩ = y) :
    fiberMapToLoops hp he (y : E) y.2 = γ := by
  have hy : p (y : E) = x := y.2
  have hz : p (hp.monodromy γ ⟨e, he⟩ : E) = x := (hp.monodromy γ ⟨e, he⟩).2
  change fiberMapToLoops hp he (y : E) hy = γ
  have hpt : (hp.monodromy γ ⟨e, he⟩ : E) = (y : E) := congrArg Subtype.val h
  have hΓ : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e (y : E)) =
      (hp.liftPathQuotient γ ⟨e, he⟩).cast rfl hpt.symm := Subsingleton.elim _ _
  calc fiberMapToLoops hp he (y : E) hy
      = (((hp.liftPathQuotient γ ⟨e, he⟩).cast rfl hpt.symm).map
          ⟨p, hp.continuous⟩).cast he.symm hy.symm := by
        rw [fiberMapToLoops, hΓ]
    _ = ((Path.Homotopic.Quotient.cast γ he hz).cast rfl
          (congrArg (fun z => p z) hpt.symm)).cast he.symm hy.symm := by
        rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient]
    _ = γ := by
        rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast]
        exact eq_of_heq (Path.Homotopic.Quotient.cast_heq _ _)

private theorem ncard_fiber_eq_card_fundamentalGroup_aux (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] {x : X} {e : E} (he : p e = x) :
    (p ⁻¹' {x}).ncard = Nat.card (FundamentalGroup X x) := by
  have hbij : Function.Bijective fun γ : Path.Homotopic.Quotient x x => hp.monodromy γ ⟨e, he⟩ := by
    refine ⟨fun γ γ' h => ?_, fun y => ?_⟩
    · have h1 := fiberMapToLoops_eq_of_monodromy_eq hp he γ
        (hp.monodromy γ' ⟨e, he⟩) h
      have h2 := fiberMapToLoops_eq_of_monodromy_eq hp he γ'
        (hp.monodromy γ' ⟨e, he⟩) rfl
      exact h1.symm.trans h2
    · have hy : p (y : E) = x := y.2
      refine ⟨fiberMapToLoops hp he (y : E) hy, ?_⟩
      have h1 := monodromy_fiberMapToLoops hp he (y : E) hy
      simpa [Subtype.ext_iff] using h1
  let loopsEquiv : Path.Homotopic.Quotient x x ≃ FundamentalGroup X x :=
    ⟨FundamentalGroup.fromPath, FundamentalGroup.toPath, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr ((Equiv.ofBijective _ hbij).symm.trans loopsEquiv)

theorem ncard_fiber_eq_card_fundamentalGroup (hp : IsCoveringMap p) [SimplyConnectedSpace E]
    {x : X} (e : p ⁻¹' {x}) :
    (p ⁻¹' {x}).ncard = Nat.card (FundamentalGroup X x) := by
  have he : p (e : E) = x := e.2
  exact ncard_fiber_eq_card_fundamentalGroup_aux hp he

end DifferentialGeometry.Topology.Covering
