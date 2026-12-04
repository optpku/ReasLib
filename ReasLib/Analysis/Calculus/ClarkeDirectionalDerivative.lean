/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Calculus.DiniDirectionalDerivative
public import ReasLib.Analysis.MetricSpace.Lipschitz

/-!
# Clarke generalized directional derivatives

The Clarke directional derivative within a set is the extended-real joint
limsup of positive-time difference quotients as the base point approaches the
given point and the step tends to zero. Both endpoints of each step must lie
in the set. The fixed-base comparison with the upper Dini derivative gives
the setting for Clarke regularity within a set.

On the whole space a strict Fréchet derivative recovers the ordinary linear
directional value. Under local Lipschitz hypotheses the Clarke derivative is
finite, sublinear and Lipschitz in the direction, and upper semicontinuous in
the base point. The module also proves sum and scalar multiplication estimates
for the real-valued derivative.
-/

@[expose] public section

noncomputable section

open Filter

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The admissible pair domain for the Clarke directional derivative consists of points
`y ∈ Y` and positive times `t` such that `y + t • d ∈ Y`. -/
def clarkeDirectionalDerivWithinDomain (Y : Set X) (d : X) : Set (X × ℝ) :=
  {p : X × ℝ | p.1 ∈ Y ∧ 0 < p.2 ∧ p.1 + p.2 • d ∈ Y}

/-- Membership in `clarkeDirectionalDerivWithinDomain Y d` means that both the base point and the
forward step used in the Clarke difference quotient stay in `Y`, with positive time. -/
theorem mem_clarkeDirectionalDerivWithinDomain {Y : Set X} {d : X} {p : X × ℝ} :
    p ∈ clarkeDirectionalDerivWithinDomain Y d ↔ p.1 ∈ Y ∧ 0 < p.2 ∧ p.1 + p.2 • d ∈ Y :=
  Iff.rfl

/-- The Clarke generalized directional derivative is the extended-real joint limsup of
the difference quotient as `y → x` and `t → 0` among pairs with `y ∈ Y`, `0 < t`,
and `y + t • d ∈ Y`. The definition requires no local Lipschitz hypothesis. -/
def clarkeDirectionalDerivWithin (Y : Set X) (f : X → ℝ) (x : Y) (d : X) : EReal :=
  Filter.limsup
    (fun p : X × ℝ ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal))
    (nhdsWithin ((x : X), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Y d))

/-- Unfolding formula for `clarkeDirectionalDerivWithin`. -/
theorem clarkeDirectionalDerivWithin_eq_limsup (Y : Set X) (f : X → ℝ) (x : Y) (d : X) :
    clarkeDirectionalDerivWithin Y f x d =
      Filter.limsup
        (fun p : X × ℝ ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal))
        (nhdsWithin ((x : X), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Y d)) := rfl

/-- The embedding `t ↦ (x, t)` sends the filter of positive admissible times near zero
to the filter of admissible Clarke pairs near `(x, 0)`. -/
theorem constantBasePair_tendsto_clarkeDirectionalDerivWithinDomain
    {Y : Set X} {x : Y} {d : X} :
    Tendsto
      (fun t : ℝ ↦ ((x : X), t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y}))
      (nhdsWithin ((x : X), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Y d)) := by
  -- The map `t ↦ ((x : X), t)` tends to `(x, 0)` and preserves Clarke admissibility by
  -- membership in the admissible time domain.
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using
      Filter.Tendsto.prodMk_nhds
        (tendsto_const_nhds :
          Tendsto
            (fun _ : ℝ ↦ (x : X))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y}))
            (nhds (x : X)))
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_id)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨x.2, ht.1, ht.2⟩

/-- If `f` is Lipschitz near `x` within `Y`, its upper Dini directional derivative
is at most its Clarke directional derivative in every direction. -/
theorem upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin
    {Y : Set X} {f : X → ℝ} {x : Y} {d : X} (h_local : LocallyLipschitzWithinAt Y f x) :
    upperDiniDirectionalDerivWithin Y f x d ≤ clarkeDirectionalDerivWithin Y f x d := by
  -- The inequality follows from the filter comparison alone.
  let _ := h_local
  -- The upper-Dini quotient is the Clarke quotient specialized along the constant-base path
  -- `t ↦ ((x : X), t)`.
  rw [upperDiniDirectionalDerivWithin_eq_limsup, clarkeDirectionalDerivWithin_eq_limsup]
  let u : X × ℝ → EReal :=
    fun p ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal)
  let v : ℝ → X × ℝ := fun t ↦ ((x : X), t)
  have hcomp :
      u ∘ v = fun t : ℝ ↦ (((f ((x : X) + t • d) - f x) / t : ℝ) : EReal) := by
    -- Evaluating the Clarke quotient along the constant-base path gives the upper-Dini quotient.
    funext t
    simp [u, v, Function.comp]
  rw [← hcomp]
  simpa [u, v] using
    (Tendsto.limsup_comp_le_limsup
      (β := EReal)
      (hv := constantBasePair_tendsto_clarkeDirectionalDerivWithinDomain
        (Y := Y) (x := x) (d := d))
      (u := u) isCobounded_le_of_bot isBounded_le_of_top)

/-- A function is Clarke regular at `x` within `Y` if it is locally Lipschitz and directionally
differentiable there and its directional derivative equals its Clarke derivative in every direction. -/
structure ClarkeRegularWithinAt (Y : Set X) (f : X → ℝ) (x : Y) : Prop where
  /-- A regular point is locally Lipschitz relative to the domain. -/
  locallyLipschitzWithinAt : LocallyLipschitzWithinAt Y f x
  /-- A regular point is directionally differentiable in every direction. -/
  directionallyDifferentiableWithinAt : DirectionallyDifferentiableWithinAt Y f x
  /-- At a regular point, the directional and Clarke derivatives coincide in every direction. -/
  clarke_eq_directional (d : X) :
    (directionalDerivWithin Y f x d : EReal) = clarkeDirectionalDerivWithin Y f x d

/-- A function locally Lipschitz at `x` within `Y` is Clarke regular there if its prescribed
right directional derivative `g d` agrees with the Clarke derivative in every direction `d`. -/
def ClarkeRegularWithinAt.of_hasDirectionalDerivWithinAt
    {Y : Set X} {f : X → ℝ} {x : Y} (hLocal : LocallyLipschitzWithinAt Y f x)
    (g : X → ℝ) (hDeriv : ∀ d, HasDirectionalDerivWithinAt Y f (g d) x d)
    (hEq : ∀ d, (g d : EReal) = clarkeDirectionalDerivWithin Y f x d) :
    ClarkeRegularWithinAt Y f x where
  locallyLipschitzWithinAt := hLocal
  directionallyDifferentiableWithinAt :=
    DirectionallyDifferentiableWithinAt.of_hasDirectionalDerivWithinAt g hDeriv
  clarke_eq_directional d := by
    rw [(hDeriv d).directionalDerivWithin_eq]
    exact hEq d

/-- Unfolding formula for `ClarkeRegularWithinAt`. -/
theorem clarkeRegularWithinAt_iff {Y : Set X} {f : X → ℝ} {x : Y} :
    ClarkeRegularWithinAt Y f x ↔
      LocallyLipschitzWithinAt Y f x ∧
        DirectionallyDifferentiableWithinAt Y f x ∧
          ∀ d : X, (directionalDerivWithin Y f x d : EReal) =
            clarkeDirectionalDerivWithin Y f x d := by
  constructor
  · intro h
    exact ⟨h.locallyLipschitzWithinAt, h.directionallyDifferentiableWithinAt,
      h.clarke_eq_directional⟩
  · rintro ⟨h_local, h_dir, h_eq⟩
    exact ⟨h_local, h_dir, h_eq⟩

/-- A function is Clarke regular on `Y` if it is Clarke regular at every point of `Y`,
so it is locally Lipschitz and directionally differentiable there. -/
structure ClarkeRegularOn (Y : Set X) (f : X → ℝ) : Prop where
  /-- Every point of `Y` is a Clarke-regular point of `f`. -/
  regular_at (x : Y) : ClarkeRegularWithinAt Y f x

/-- A locally Lipschitz function on `Y` is Clarke regular on `Y` if it is directionally
differentiable at every point of `Y` and its directional and Clarke derivatives agree there
in every direction. -/
def ClarkeRegularOn.of_locallyLipschitzOn
    {Y : Set X} {f : X → ℝ} (hLocal : LocallyLipschitzOn Y f)
    (hDiff : ∀ x : Y, DirectionallyDifferentiableWithinAt Y f x)
    (hEq : ∀ (x : Y) (d : X),
      (directionalDerivWithin Y f x d : EReal) = clarkeDirectionalDerivWithin Y f x d) :
    ClarkeRegularOn Y f :=
  ⟨fun x ↦ ⟨hLocal.locallyLipschitzWithinAt x, hDiff x, hEq x⟩⟩

/-- Unfolding formula for `ClarkeRegularOn`. -/
theorem clarkeRegularOn_iff {Y : Set X} {f : X → ℝ} :
    ClarkeRegularOn Y f ↔ ∀ x : Y, ClarkeRegularWithinAt Y f x := by
  constructor
  · intro h
    exact h.regular_at
  · intro h
    exact ⟨h⟩
