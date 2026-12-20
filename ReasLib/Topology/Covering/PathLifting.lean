/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import ReasLib.Topology.Covering.PathConnected

/-!
# Unique path lifting and injective monodromy

A path in the base of a covering map has a unique continuous lift once its
starting point in the initial fiber is fixed. If the total space is simply
connected, the endpoint of this lift determines the homotopy class of the
base path relative to its endpoints. In that case two lifts with common
endpoints are homotopic relative to those endpoints, and projection gives
a homotopy between the base paths.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 2.
-/

public section

open scoped unitInterval

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A continuous path in the base of a covering map has a unique continuous lift starting at
any prescribed point over the initial value of the path. -/
theorem IsCoveringMap.existsUnique_liftPath {p : E → B} (cov : IsCoveringMap p)
    (γ : C(I, B)) (e : E) (h₀ : γ 0 = p e) :
    ∃! Γ : C(I, E), p ∘ Γ = γ ∧ Γ 0 = e := by
  refine ⟨cov.liftPath γ e h₀, ⟨cov.liftPath_lifts γ e h₀, cov.liftPath_zero γ e h₀⟩, ?_⟩
  intro Γ hΓ
  exact (cov.eq_liftPath_iff' h₀).2 hΓ

/-- For a covering map with simply connected total space, the endpoint of the lift from a
fixed point over `x` determines the homotopy class of a path from `x` to `y`. -/
theorem IsCoveringMap.monodromy_injective_of_simplyConnected [SimplyConnectedSpace E]
    {p : E → B} (cov : IsCoveringMap p) {x y : B} (e : p ⁻¹' {x}) :
    Function.Injective (fun γ : Path.Homotopic.Quotient x y ↦ cov.monodromy γ e) := by
  intro γ₀ γ₁ h
  have hend : (cov.monodromy γ₀ e).1 = (cov.monodromy γ₁ e).1 :=
    congrArg Subtype.val h
  have hlift : cov.liftPathQuotient γ₀ e = (cov.liftPathQuotient γ₁ e).cast rfl hend :=
    Subsingleton.elim _ _
  have lift_projects (γ : Path.Homotopic.Quotient x y) :
      ((cov.liftPathQuotient γ e).map ⟨p, cov.continuous⟩) ≍ γ := by
    rw [cov.map_liftPathQuotient]
    exact Path.Homotopic.Quotient.cast_heq e.2 (cov.monodromy γ e).2
  have hproject := congrArg
    (fun q : Path.Homotopic.Quotient e.1 (cov.monodromy γ₀ e).1 ↦
      q.map ⟨p, cov.continuous⟩) hlift
  have hcast : ((cov.liftPathQuotient γ₁ e).cast rfl hend).map ⟨p, cov.continuous⟩ ≍
      (cov.liftPathQuotient γ₁ e).map ⟨p, cov.continuous⟩ := by
    rw [Path.Homotopic.Quotient.map_cast]
    exact Path.Homotopic.Quotient.cast_heq rfl (congrArg p hend)
  exact eq_of_heq ((lift_projects γ₀).symm.trans
    ((heq_of_eq hproject).trans (hcast.trans (lift_projects γ₁))))

namespace IsPathConnectedCoveringMap

variable {p : E → B}

/-- For a path-connected covering map, a continuous path in the base and a point in the fiber
over its initial value determine a unique continuous lift starting at that point. -/
theorem existsUnique_liftPath (hp : IsPathConnectedCoveringMap p) (gamma : C(I, B)) (e : E)
    (h0 : gamma 0 = p e) :
    ∃! Gamma : C(I, E), p ∘ Gamma = gamma ∧ Gamma 0 = e := by
  exact hp.isCoveringMap.existsUnique_liftPath gamma e h0

end IsPathConnectedCoveringMap
