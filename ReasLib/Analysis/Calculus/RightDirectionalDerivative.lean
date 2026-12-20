/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Right directional derivatives

The right directional derivative along `h` is the derivative at zero of
`t ↦ F (x + t • h)` on the nonnegative half-line. Line derivatives and
Fréchet derivatives supply such right derivatives.

For a real-valued function restricted to a set, the module takes the
derivative along admissible times and requires the forward ray to remain
in the set for sufficiently small positive times. For functions defined on
a subtype, it also gives a right difference quotient and characterizes its
unique limit at an interior point.
-/

@[expose] public section

noncomputable section

universe u v

section

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `HasOneSidedDirectionalDerivAt F v x h` means that the right directional derivative of
`F : X → Y` at `x` in the direction `h` exists and equals `v`. -/
def HasOneSidedDirectionalDerivAt (F : X → Y) (v : Y) (x h : X) : Prop :=
  HasDerivWithinAt (fun t : ℝ ↦ F (x + t • h)) v (Set.Ici 0) 0

/-- The right directional derivative value `F'(x; h)` of `F : X → Y` at `x` in the direction
`h`, computed as the derivative within `Set.Ici 0` of `t ↦ F (x + t • h)` at zero.
The value is zero when this restriction is not differentiable within the half-line at zero. -/
def oneSidedDirectionalDeriv (F : X → Y) (x h : X) : Y :=
  derivWithin (fun t : ℝ ↦ F (x + t • h)) (Set.Ici 0) 0

/-- If the right directional derivative of `F` at `x` in the
direction `h` exists with value `v`, then `oneSidedDirectionalDeriv F x h` recovers that
value. -/
theorem HasOneSidedDirectionalDerivAt.oneSidedDirectionalDeriv_eq
    {F : X → Y} {v : Y} {x h : X}
    (hF : HasOneSidedDirectionalDerivAt F v x h) :
    oneSidedDirectionalDeriv F x h = v := by
  -- Unfold the one-sided wrapper definitions to reach the standard `derivWithin` statement.
  simp only [HasOneSidedDirectionalDerivAt, oneSidedDirectionalDeriv] at hF ⊢
  -- Recover the derivative value from the existing `HasDerivWithinAt` witness on `Set.Ici 0`.
  exact hF.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))

/-- A two-sided line derivative of `F` at `x` in direction `h` also computes the right
directional derivative along the ray `x + t • h`. -/
theorem HasLineDerivAt.oneSidedDirectionalDeriv_eq
    {F : X → Y} {v : Y} {x h : X} (hF : HasLineDerivAt ℝ F v x h) :
    oneSidedDirectionalDeriv F x h = v := by
  have hslice : HasDerivAt (fun t : ℝ ↦ F (x + t • h)) v 0 := hF
  have hright : HasOneSidedDirectionalDerivAt F v x h :=
    hslice.hasDerivWithinAt (s := Set.Ici 0)
  exact hright.oneSidedDirectionalDeriv_eq

end

/-- If a real-valued function `f` is differentiable at `xBar`, its right directional
derivative along `s` equals its Fréchet derivative at `xBar` applied to `s`.
The line derivative gives the derivative at zero of `α ↦ f (xBar + α • s)`, which restricts
to the nonnegative half-line. -/
theorem DifferentiableAt.hasOneSidedDirectionalDerivAt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {xBar s : E} (hf : DifferentiableAt ℝ f xBar) :
    HasOneSidedDirectionalDerivAt f (fderiv ℝ f xBar s) xBar s := by
  have hslice : HasDerivAt (fun α : ℝ ↦ f (xBar + α • s)) (fderiv ℝ f xBar s) 0 := by
    simpa only [HasLineDerivAt] using hf.hasFDerivAt.hasLineDerivAt s
  exact hslice.hasDerivWithinAt (s := Set.Ici 0)

open Filter

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `HasDirectionalTraceWithinDomain Y x d` means that the forward ray `x + t • d` stays in `Y`
for all sufficiently small positive `t`. -/
def HasDirectionalTraceWithinDomain (Y : Set X) (x : Y) (d : X) : Prop :=
  ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (x : X) + t • d ∈ Y

/-- Unfolding formula for `HasDirectionalTraceWithinDomain`. -/
theorem hasDirectionalTraceWithinDomain_iff {Y : Set X} {x : Y} {d : X} :
    HasDirectionalTraceWithinDomain Y x d ↔
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (x : X) + t • d ∈ Y :=
  Iff.rfl

/-- The one-sided time domain used for directional derivatives along `d` inside `Y`. -/
def directionalDerivWithinDomain (Y : Set X) (x : Y) (d : X) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (x : X) + t • d ∈ Y}

/-- Membership in `directionalDerivWithinDomain Y x d` means nonnegative time and domain
membership along the ray starting at `x` in direction `d`. -/
theorem mem_directionalDerivWithinDomain {Y : Set X} {x : Y} {d : X} {t : ℝ} :
    t ∈ directionalDerivWithinDomain Y x d ↔ 0 ≤ t ∧ (x : X) + t • d ∈ Y :=
  Iff.rfl

/-- The right directional derivative of `f` at `x` within `Y` in direction `d` has value `f'`
if the forward ray stays in `Y` for small positive times and `t ↦ f (x + t • d)` has
derivative `f'` at zero within the admissible nonnegative times. -/
structure HasDirectionalDerivWithinAt
    (Y : Set X) (f : X → ℝ) (f' : ℝ) (x : Y) (d : X) : Prop where
  /-- The forward ray `x + t • d` stays in the domain `Y` for small positive `t`. -/
  hasDirectionalTraceWithinDomain : HasDirectionalTraceWithinDomain Y x d
  /-- The curve `t ↦ f (x + t • d)` has right derivative `f'` at `0` along the admissible
  nonnegative times staying in `Y`. -/
  hasDerivWithinAt :
    HasDerivWithinAt
      (fun t : ℝ ↦ f ((x : X) + t • d))
      f'
      (directionalDerivWithinDomain Y x d)
      0

/-- Unfolding formula for `HasDirectionalDerivWithinAt`. -/
theorem hasDirectionalDerivWithinAt_iff
    {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X} :
    HasDirectionalDerivWithinAt Y f f' x d ↔
      HasDirectionalTraceWithinDomain Y x d ∧
        HasDerivWithinAt
          (fun t : ℝ ↦ f ((x : X) + t • d))
          f'
          (directionalDerivWithinDomain Y x d)
          0 := by
  constructor
  · intro h
    exact ⟨h.hasDirectionalTraceWithinDomain, h.hasDerivWithinAt⟩
  · rintro ⟨htrace, hderiv⟩
    exact ⟨htrace, hderiv⟩

/-- The directional derivative value is the derivative at zero of `t ↦ f (x + t • d)`
within the nonnegative times for which the ray lies in `Y`. -/
def directionalDerivWithin (Y : Set X) (f : X → ℝ) (x : Y) (d : X) : ℝ :=
  derivWithin
    (fun t : ℝ ↦ f ((x : X) + t • d))
    (directionalDerivWithinDomain Y x d)
    0

/-- Unfolding formula for `directionalDerivWithin`. -/
theorem directionalDerivWithin_eq_derivWithin (Y : Set X) (f : X → ℝ) (x : Y) (d : X) :
    directionalDerivWithin Y f x d =
      derivWithin
        (fun t : ℝ ↦ f ((x : X) + t • d))
        (directionalDerivWithinDomain Y x d)
        0 :=
  rfl

/-- If the forward ray stays in `Y` for small positive times, the admissible time domain
agrees with `Set.Ici 0` near zero. -/
theorem directionalDerivWithinDomain_eventuallyEq_Ici
    {Y : Set X} {x : Y} {d : X} (htrace : HasDirectionalTraceWithinDomain Y x d) :
    directionalDerivWithinDomain Y x d =ᶠ[nhds (0 : ℝ)] Set.Ici 0 := by
  -- Restrict to a neighborhood where every positive time already stays inside `Y`.
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp htrace with ⟨u, hu_nhds, hu_subset⟩
  refine Filter.mem_of_superset hu_nhds ?_
  intro t htu
  apply propext
  constructor
  · intro ht
    exact ht.1
  · intro ht0
    refine ⟨ht0, ?_⟩
    by_cases hzero : t = 0
    · simp [hzero, x.2]
    · exact hu_subset ⟨htu, lt_of_le_of_ne ht0 (Ne.symm hzero)⟩

/-- If the forward ray stays in `Y` for small positive times, a scalar derivative of
`t ↦ f (x + t • d)` at zero within `Set.Ici 0` gives the same directional derivative within `Y`. -/
def HasDirectionalDerivWithinAt.of_hasDerivWithinAt_Ici
    {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X}
    (htrace : HasDirectionalTraceWithinDomain Y x d)
    (hderiv : HasDerivWithinAt (fun t : ℝ ↦ f ((x : X) + t • d)) f' (Set.Ici 0) 0) :
    HasDirectionalDerivWithinAt Y f f' x d :=
  ⟨htrace, (hasDerivWithinAt_congr_set
    (directionalDerivWithinDomain_eventuallyEq_Ici htrace)).mpr hderiv⟩

/-- If the directional derivative exists with value `f'`, then `directionalDerivWithin Y f x d`
recovers that value. -/
theorem HasDirectionalDerivWithinAt.directionalDerivWithin_eq
    {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X}
    (h : HasDirectionalDerivWithinAt Y f f' x d) :
    directionalDerivWithin Y f x d = f' := by
  -- Normalize the admissible time domain to `Set.Ici 0` so the standard one-sided derivative API
  -- can recover the derivative value.
  have hdomain :
      directionalDerivWithinDomain Y x d =ᶠ[nhds (0 : ℝ)] Set.Ici 0 :=
    directionalDerivWithinDomain_eventuallyEq_Ici h.hasDirectionalTraceWithinDomain
  have hderivIci :
      HasDerivWithinAt
        (fun t : ℝ ↦ f ((x : X) + t • d))
        f'
        (Set.Ici 0)
        0 := by
    exact h.hasDerivWithinAt.congr_set hdomain
  -- With the normalized domain in place, `derivWithin` equals the prescribed derivative.
  unfold directionalDerivWithin
  rw [derivWithin_congr_set hdomain]
  exact hderivIci.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))

/-- Puncturing the admissible time domain at zero leaves exactly the positive times
for which the forward ray stays in `Y`. -/
theorem directionalDerivWithinDomain_sdiff_zero_eq
    {Y : Set X} {x : Y} {d : X} :
    directionalDerivWithinDomain Y x d \ ({0} : Set ℝ) =
      Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y} := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨ht, ht0⟩
    have htne : t ≠ 0 := by simpa using ht0
    exact ⟨lt_of_le_of_ne ht.1 htne.symm, ht.2⟩
  · rintro ⟨ht0, htY⟩
    refine ⟨⟨le_of_lt ht0, htY⟩, ?_⟩
    simpa using ht0.ne'

/-- A function is directionally differentiable at `x` within `Y` if every direction
admits a right directional derivative there. -/
structure DirectionallyDifferentiableWithinAt (Y : Set X) (f : X → ℝ) (x : Y) : Prop where
  /-- Every direction has a right directional derivative at `x` within the domain `Y`. -/
  exists_hasDirectionalDerivWithinAt (d : X) :
    ∃ f' : ℝ, HasDirectionalDerivWithinAt Y f f' x d

/-- A family `g` of right directional derivative values for `f` at `x` within `Y` gives
directional differentiability there when `g d` is a derivative in every direction `d`. -/
def DirectionallyDifferentiableWithinAt.of_hasDirectionalDerivWithinAt
    {Y : Set X} {f : X → ℝ} {x : Y} (g : X → ℝ)
    (h : ∀ d, HasDirectionalDerivWithinAt Y f (g d) x d) :
    DirectionallyDifferentiableWithinAt Y f x :=
  ⟨fun d ↦ ⟨g d, h d⟩⟩

/-- Unfolding formula for `DirectionallyDifferentiableWithinAt`. -/
theorem directionallyDifferentiableWithinAt_iff {Y : Set X} {f : X → ℝ} {x : Y} :
    DirectionallyDifferentiableWithinAt Y f x ↔
      ∀ d : X, ∃ f' : ℝ, HasDirectionalDerivWithinAt Y f f' x d := by
  constructor
  · intro h
    exact h.exists_hasDirectionalDerivWithinAt
  · intro h
    exact ⟨h⟩

/-- On the whole space, the admissible directional times are precisely the nonnegative reals. -/
private theorem directionalDerivWithinDomain_univ (x d : X) :
    directionalDerivWithinDomain Set.univ ⟨x, by simp⟩ d = Set.Ici 0 := by
  ext t
  simp [directionalDerivWithinDomain]

/-- On the whole space, a prescribed directional derivative within the domain is
equivalent to the one-sided directional derivative with the same value. -/
theorem hasDirectionalDerivWithinAt_univ_iff_hasOneSidedDirectionalDerivAt
    {f : X → ℝ} {f' : ℝ} {x d : X} :
    HasDirectionalDerivWithinAt Set.univ f f' ⟨x, by simp⟩ d ↔
      HasOneSidedDirectionalDerivAt f f' x d := by
  rw [hasDirectionalDerivWithinAt_iff]
  constructor
  · rintro ⟨_, hderiv⟩
    rw [HasOneSidedDirectionalDerivAt]
    simpa [directionalDerivWithinDomain_univ x d] using hderiv
  · intro h
    refine ⟨?_, ?_⟩
    · rw [hasDirectionalTraceWithinDomain_iff]
      exact Filter.Eventually.of_forall (fun t ↦ by simp)
    · rw [HasOneSidedDirectionalDerivAt] at h
      simpa [directionalDerivWithinDomain_univ x d] using h

/-- On the whole space, the directional derivative within the domain equals the
one-sided directional derivative. -/
theorem directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv
    (f : X → ℝ) (x d : X) :
    directionalDerivWithin Set.univ f ⟨x, by simp⟩ d = oneSidedDirectionalDeriv f x d := by
  unfold directionalDerivWithin oneSidedDirectionalDeriv
  rw [directionalDerivWithinDomain_univ x d]

/-- On the whole space, directional differentiability is equivalent to existence
of a one-sided directional derivative in each direction. -/
theorem directionallyDifferentiableWithinAt_univ_iff
    {f : X → ℝ} {x : X} :
    DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩ ↔
      ∀ d : X, ∃ f' : ℝ, HasOneSidedDirectionalDerivAt f f' x d := by
  rw [directionallyDifferentiableWithinAt_iff]
  constructor
  · intro h d
    rcases h d with ⟨f', hf'⟩
    exact ⟨f', hasDirectionalDerivWithinAt_univ_iff_hasOneSidedDirectionalDerivAt.mp hf'⟩
  · intro h d
    rcases h d with ⟨f', hf'⟩
    exact ⟨f', hasDirectionalDerivWithinAt_univ_iff_hasOneSidedDirectionalDerivAt.mpr hf'⟩


/-- The right directional difference quotient of a function on a subtype `s`, based at `x`
in direction `v`. At times with `x + t • v ∈ s` it is the scaled difference of the two
function values, and at all other times it is zero. -/
def rightDirectionalQuotientWithin
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Set X) (f : s → Y) (x : s) (v : X) : ℝ → Y := by
  classical
  exact fun t ↦
    if ht : (x : X) + t • v ∈ s then
      t⁻¹ • (f ⟨(x : X) + t • v, ht⟩ - f x)
    else 0

open scoped Topology

/-- A function on a subtype `s` is right directionally differentiable at `x` in direction `v`
if `x` is interior to `s` and the directional difference quotient has a limit as `t` tends
to zero through positive times with `x + t • v ∈ s`. -/
def RightDirectionallyDifferentiableWithinAt
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Set X) (f : s → Y) (x : s) (v : X) : Prop :=
  (x : X) ∈ interior s ∧
    ∃ L : Y, Tendsto (rightDirectionalQuotientWithin s f x v)
      (nhdsWithin (0 : ℝ) {t : ℝ | 0 < t ∧ (x : X) + t • v ∈ s}) (𝓝 L)

/-- The right directional derivative of `f` at `x` in direction `v`, selected from the
existence of the limit along positive times with `x + t • v ∈ s`. -/
def rightDirectionalDerivWithin
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Set X) (f : s → Y) (x : s) (v : X)
    (h : RightDirectionallyDifferentiableWithinAt s f x v) : Y :=
  Classical.choose h.2

/-- The directional difference quotient tends to the selected right directional derivative
along positive times for which the ray remains in the domain. -/
theorem rightDirectionalDerivWithin_spec
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {f : s → Y} {x : s} {v : X}
    (h : RightDirectionallyDifferentiableWithinAt s f x v) :
    Tendsto (rightDirectionalQuotientWithin s f x v)
      (nhdsWithin (0 : ℝ) {t : ℝ | 0 < t ∧ (x : X) + t • v ∈ s})
      (𝓝 (rightDirectionalDerivWithin s f x v h)) :=
  Classical.choose_spec h.2

/-- Any limit of the directional difference quotient along positive admissible times equals
the selected right directional derivative at the interior base point. -/
theorem rightDirectionalDerivWithin_eq_of_tendsto
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {f : s → Y} {x : s} {v : X} {L : Y}
    (h : RightDirectionallyDifferentiableWithinAt s f x v)
    (hL : Tendsto (rightDirectionalQuotientWithin s f x v)
      (nhdsWithin (0 : ℝ) {t : ℝ | 0 < t ∧ (x : X) + t • v ∈ s}) (𝓝 L)) :
    rightDirectionalDerivWithin s f x v h = L := by
  have hcont : Continuous (fun t : ℝ ↦ (x : X) + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hs : s ∈ 𝓝 ((x : X) + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp h.1
  have htimes : {t : ℝ | (x : X) + t • v ∈ s} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds hs
  have hfilter :
      nhdsWithin (0 : ℝ) (Set.Ioi 0) =
        nhdsWithin (0 : ℝ) {t : ℝ | 0 < t ∧ (x : X) + t • v ∈ s} :=
    nhdsWithin_restrict' (Set.Ioi 0) htimes
  have hspec := rightDirectionalDerivWithin_spec h
  rw [← hfilter] at hspec hL
  exact tendsto_nhds_unique hspec hL
