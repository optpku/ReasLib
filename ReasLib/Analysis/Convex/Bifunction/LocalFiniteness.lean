/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ImproperFunction.Midpoint
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Bifunction.Domain
import ReasLib.Analysis.Convex.ImproperFunction.Segment
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Abel

/-!
# Local finiteness of extended-real bifunctions

`Bifunction.FiniteNear` means that a kernel avoids both infinities on a neighborhood
of a point in the product space. This is equivalent to membership in the interior of
its joint finite domain. Every such interior point of `Bifunction.saddleFinitenessDomain`
lies in a product of open convex neighborhoods on which the kernel is finite.

For a kernel that is concave in the first variable and convex in the second, finiteness
at the four axis points of a reflected rectangle forces any infinite corner to give an
alternating pattern of positive and negative infinities around the corners. The pattern
persists under shrinking in either coordinate when the corresponding slice midpoints
have finite values. If the central slices are locally finite and finiteness at the four
axis points implies finiteness at the corner, the kernel is finite on an open convex
rectangle about the center.
-/

@[expose] public section

namespace Bifunction

/-- An extended-real kernel is finite near a point when it avoids both infinities on an open
neighborhood of the point in the product topology. -/
def FiniteNear {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ N : Set ((Fin m → ℝ) × (Fin n → ℝ)),
    IsOpen N ∧ (u, v) ∈ N ∧
      ∀ p ∈ N, K p.1 p.2 ≠ (⊤ : EReal) ∧ K p.1 p.2 ≠ (⊥ : EReal)

/-- Local finiteness of a kernel is membership in the interior of its uncurried finite domain. -/
theorem finiteNear_iff_mem_interior_finite_domain {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {u : Fin m → ℝ} {v : Fin n → ℝ} :
    FiniteNear K u v ↔ (u, v) ∈ interior (finite_domain (Function.uncurry K)) := by
  constructor
  · rintro ⟨N, hN, hp, hfin⟩
    exact interior_maximal (fun p hp => mem_finite_domain_iff.mpr (hfin p hp)) hN hp
  · intro hp
    exact ⟨_, isOpen_interior, hp, fun p h =>
      (mem_finite_domain_iff (f := Function.uncurry K)).mp (interior_subset h)⟩

private lemma reflected_mem_ball {k : ℕ} {c x : Fin k → ℝ} {ε : ℝ}
    (hx : x ∈ Metric.ball c ε) : 2 • c - x ∈ Metric.ball c ε := by
  have h := AffineIsometryEquiv.dist_pointReflection_fixed
    (𝕜 := ℝ) (V := Fin k → ℝ) (P := Fin k → ℝ) c x
  have hcoord : AffineIsometryEquiv.pointReflection ℝ c x = 2 • c - x := by
    rw [AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, two_nsmul]
    abel
  rwa [← hcoord, Metric.mem_ball, h]

private lemma midpoint_reflected {k : ℕ} (c x : Fin k → ℝ) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 • c - x) = c := by
  have h := AffineEquiv.midpoint_pointReflection_right (R := ℝ) c x
  have hcoord : AffineEquiv.pointReflection ℝ c x = 2 • c - x := by
    rw [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, two_nsmul]
    abel
  rw [hcoord, midpoint_eq_smul_add, smul_add] at h
  simpa [invOf_eq_inv, one_div] using h

/-- For a globally concave–convex kernel with finite values at the four axis points, a
`⊤` corner forces the three reflected corners to have values `⊥`, `⊤`, and `⊥`. -/
lemma reflectedCorners_of_eq_top
    {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    {u : Fin m → ℝ} {v : Fin n → ℝ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hxvFinite : K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal))
    (hxRefvFinite : K (2 • u - x) v ≠ (⊤ : EReal) ∧ K (2 • u - x) v ≠ (⊥ : EReal))
    (huyFinite : K u y ≠ (⊤ : EReal) ∧ K u y ≠ (⊥ : EReal))
    (huyRefFinite : K u (2 • v - y) ≠ (⊤ : EReal) ∧ K u (2 • v - y) ≠ (⊥ : EReal))
    (hxyTop : K x y = (⊤ : EReal)) :
    K (2 • u - x) y = (⊥ : EReal) ∧
      K (2 • u - x) (2 • v - y) = (⊤ : EReal) ∧
      K x (2 • v - y) = (⊥ : EReal) := by
  let gFirst : (Fin m → ℝ) → EReal := fun z => -K z y
  have hxRefyTop : gFirst (2 • u - x) = (⊤ : EReal) :=
    ERealConvex.eq_top_of_midpoint_ne_bot
      (g := gFirst) (x := x) (y := 2 • u - x) (m := u)
      (hConv := hK.1 y)
      (hMid := midpoint_reflected u x)
      (hmNeBot := by simpa [gFirst] using huyFinite.1)
      (hxBot := by simpa [gFirst, hxyTop])
  have hxRefyBot : K (2 • u - x) y = (⊥ : EReal) := by
    -- Negating the reflected first slice converts the top value back to `K = ⊥`.
    simpa [gFirst] using hxRefyTop
  let gSecond : (Fin n → ℝ) → EReal := K (2 • u - x)
  have hxRefyRefTop : gSecond (2 • v - y) = (⊤ : EReal) :=
    ERealConvex.eq_top_of_midpoint_ne_bot
      (g := gSecond) (x := y) (y := 2 • v - y) (m := v)
      (hConv := hK.2 (2 • u - x))
      (hMid := midpoint_reflected v y)
      (hmNeBot := hxRefvFinite.2)
      (hxBot := by simpa [gSecond] using hxRefyBot)
  have hxRefyRefTop' : K (2 • u - x) (2 • v - y) = (⊤ : EReal) := by
    -- The reflected second slice now reaches `⊤` at the opposite corner.
    simpa [gSecond] using hxRefyRefTop
  let gFirstRef : (Fin m → ℝ) → EReal := fun z => -K z (2 • v - y)
  have hxyRefTop : gFirstRef x = (⊤ : EReal) :=
    ERealConvex.eq_top_of_midpoint_ne_bot
      (g := gFirstRef) (x := 2 • u - x) (y := x) (m := u)
      (hConv := hK.1 (2 • v - y))
      (hMid := by
        simpa [add_comm] using midpoint_reflected u x)
      (hmNeBot := by simpa [gFirstRef] using huyRefFinite.1)
      (hxBot := by simpa [gFirstRef] using hxRefyRefTop')
  have hxyRefBot : K x (2 • v - y) = (⊥ : EReal) := by
    -- Negating again identifies the final corner as `⊥`.
    simpa [gFirstRef] using hxyRefTop
  exact ⟨hxRefyBot, hxRefyRefTop', hxyRefBot⟩

/-- For a globally concave–convex kernel with finite values at the four axis points, a
`⊥` corner forces the three reflected corners to have values `⊤`, `⊥`, and `⊤`. -/
lemma reflectedCorners_of_eq_bot
    {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    {u : Fin m → ℝ} {v : Fin n → ℝ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hxvFinite : K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal))
    (hxRefvFinite : K (2 • u - x) v ≠ (⊤ : EReal) ∧ K (2 • u - x) v ≠ (⊥ : EReal))
    (huyFinite : K u y ≠ (⊤ : EReal) ∧ K u y ≠ (⊥ : EReal))
    (huyRefFinite : K u (2 • v - y) ≠ (⊤ : EReal) ∧ K u (2 • v - y) ≠ (⊥ : EReal))
    (hxyBot : K x y = (⊥ : EReal)) :
    K (2 • u - x) y = (⊤ : EReal) ∧
      K (2 • u - x) (2 • v - y) = (⊥ : EReal) ∧
      K x (2 • v - y) = (⊤ : EReal) := by
  let gSecond : (Fin n → ℝ) → EReal := K x
  have hxyRefTop : gSecond (2 • v - y) = (⊤ : EReal) :=
    ERealConvex.eq_top_of_midpoint_ne_bot
      (g := gSecond) (x := y) (y := 2 • v - y) (m := v)
      (hConv := hK.2 x)
      (hMid := midpoint_reflected v y)
      (hmNeBot := hxvFinite.2)
      (hxBot := by simpa [gSecond] using hxyBot)
  have hxyRefTop' : K x (2 • v - y) = (⊤ : EReal) := by
    -- The second-variable convex slice propagates `⊥` to `⊤` across the reflection.
    simpa [gSecond] using hxyRefTop
  let gFirstRef : (Fin m → ℝ) → EReal := fun z => -K z (2 • v - y)
  have hxRefyRefTop : gFirstRef (2 • u - x) = (⊤ : EReal) :=
    ERealConvex.eq_top_of_midpoint_ne_bot
      (g := gFirstRef) (x := x) (y := 2 • u - x) (m := u)
      (hConv := hK.1 (2 • v - y))
      (hMid := midpoint_reflected u x)
      (hmNeBot := by simpa [gFirstRef] using huyRefFinite.1)
      (hxBot := by simpa [gFirstRef] using hxyRefTop')
  have hxRefyRefBot : K (2 • u - x) (2 • v - y) = (⊥ : EReal) := by
    -- Undo the negation in the reflected first slice.
    simpa [gFirstRef] using hxRefyRefTop
  let gSecondRef : (Fin n → ℝ) → EReal := K (2 • u - x)
  have hxRefyTop : gSecondRef y = (⊤ : EReal) :=
    ERealConvex.eq_top_of_midpoint_ne_bot
      (g := gSecondRef) (x := 2 • v - y) (y := y) (m := v)
      (hConv := hK.2 (2 • u - x))
      (hMid := by
        simpa [add_comm] using midpoint_reflected v y)
      (hmNeBot := hxRefvFinite.2)
      (hxBot := by simpa [gSecondRef] using hxRefyRefBot)
  have hxRefyTop' : K (2 • u - x) y = (⊤ : EReal) := by
    -- The last convexity step closes the bottom-corner checkerboard pattern.
    simpa [gSecondRef] using hxRefyTop
  exact ⟨hxRefyTop', hxRefyRefBot, hxyRefTop'⟩

/-- A globally concave–convex kernel is finite on an open convex rectangle about `(u, v)`
if its central slices are locally finite and finiteness at the four reflected axis points
implies finiteness at the mixed corner. -/
lemma finiteRectangle_of_axis_and_corner_finite
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    {C0 : Set (Fin m → ℝ)} {D0 : Set (Fin n → ℝ)}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    (hC0open : IsOpen C0) (huC0 : u ∈ C0)
    (hD0open : IsOpen D0) (hvD0 : v ∈ D0)
    (hFirstFinite : ∀ x ∈ C0, K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal))
    (hSecondFinite : ∀ y ∈ D0, K u y ≠ (⊤ : EReal) ∧ K u y ≠ (⊥ : EReal))
    (hCornerFinite :
      ∀ {x : Fin m → ℝ} {y : Fin n → ℝ},
        K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal) →
          K (2 • u - x) v ≠ (⊤ : EReal) ∧ K (2 • u - x) v ≠ (⊥ : EReal) →
            K u y ≠ (⊤ : EReal) ∧ K u y ≠ (⊥ : EReal) →
              K u (2 • v - y) ≠ (⊤ : EReal) ∧ K u (2 • v - y) ≠ (⊥ : EReal) →
                K x y ≠ (⊤ : EReal) ∧ K x y ≠ (⊥ : EReal)) :
    ∃ C : Set (Fin m → ℝ), ∃ D : Set (Fin n → ℝ),
      IsOpen C ∧ u ∈ C ∧ Convex ℝ C ∧
      IsOpen D ∧ v ∈ D ∧ Convex ℝ D ∧
        ∀ x ∈ C, ∀ y ∈ D, K x y ≠ (⊤ : EReal) ∧ K x y ≠ (⊥ : EReal) := by
  rcases Metric.mem_nhds_iff.mp (hC0open.mem_nhds huC0) with ⟨εC, hεC, hBallC⟩
  rcases Metric.mem_nhds_iff.mp (hD0open.mem_nhds hvD0) with ⟨εD, hεD, hBallD⟩
  let ε : ℝ := min εC εD
  let C : Set (Fin m → ℝ) := Metric.ball u ε
  let D : Set (Fin n → ℝ) := Metric.ball v ε
  have hε : 0 < ε := lt_min hεC hεD
  refine ⟨C, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The direct bridge uses smaller symmetric balls around `u` and `v`.
    simpa [C] using isOpen_ball
  · -- The center stays in the first shrunken ball.
    simpa [C, ε, Metric.mem_ball] using hε
  · -- Open metric balls are convex in these Euclidean coordinate spaces.
    simpa [C] using convex_ball u ε
  · -- The second shrunken ball is open for the same reason.
    simpa [D] using isOpen_ball
  · -- Its center also lies in the ball.
    simpa [D, ε, Metric.mem_ball] using hε
  · -- The second ball is convex as well.
    simpa [D] using convex_ball v ε
  · intro x hx y hy
    let xRef : Fin m → ℝ := 2 • u - x
    let yRef : Fin n → ℝ := 2 • v - y
    have hxRef_mem : xRef ∈ C := by
      -- Reflection across `u` stays inside the symmetric first ball.
      simpa [C, xRef] using
        reflected_mem_ball (c := u) (x := x) (ε := ε) hx
    have hyRef_mem : yRef ∈ D := by
      -- The same symmetry holds in the second coordinate ball.
      simpa [D, yRef] using
        reflected_mem_ball (c := v) (x := y) (ε := ε) hy
    have hxFinite : K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal) :=
      hFirstFinite x <| hBallC <| by
        have hxDist : dist x u < ε := by
          simpa [C, Metric.mem_ball] using hx
        have hxDistC0 : dist x u < εC := lt_of_lt_of_le hxDist (min_le_left _ _)
        simpa [Metric.mem_ball] using hxDistC0
    have hxRefFinite : K xRef v ≠ (⊤ : EReal) ∧ K xRef v ≠ (⊥ : EReal) :=
      hFirstFinite xRef <| hBallC <| by
        have hxRefDist : dist xRef u < ε := by
          simpa [C, Metric.mem_ball] using hxRef_mem
        have hxRefDistC0 : dist xRef u < εC := lt_of_lt_of_le hxRefDist (min_le_left _ _)
        simpa [Metric.mem_ball] using hxRefDistC0
    have hyFinite : K u y ≠ (⊤ : EReal) ∧ K u y ≠ (⊥ : EReal) :=
      hSecondFinite y <| hBallD <| by
        have hyDist : dist y v < ε := by
          simpa [D, Metric.mem_ball] using hy
        have hyDistD0 : dist y v < εD := lt_of_lt_of_le hyDist (min_le_right _ _)
        simpa [Metric.mem_ball] using hyDistD0
    have hyRefFinite : K u yRef ≠ (⊤ : EReal) ∧ K u yRef ≠ (⊥ : EReal) :=
      hSecondFinite yRef <| hBallD <| by
        have hyRefDist : dist yRef v < ε := by
          simpa [D, Metric.mem_ball] using hyRef_mem
        have hyRefDistD0 : dist yRef v < εD := lt_of_lt_of_le hyRefDist (min_le_right _ _)
        simpa [Metric.mem_ball] using hyRefDistD0
    -- Once the reflected axis points are known to be finite, the remaining mixed-corner claim is
    -- exactly the delegated checkerboard-exclusion input.
    exact hCornerFinite hxFinite hxRefFinite hyFinite hyRefFinite

/-- Shrinking a reflected checkerboard by a positive step at most one in the second
coordinate preserves its alternating `⊤/⊥` pattern when the two second slices are
convex and finite at their centers, under global slice convexity and concavity. -/
theorem checkerboard_shrink_second
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : (∀ b, ConvexFunction (fun a => -K a b)) ∧
      (∀ a, ConvexFunction (K a)))
    {u : Fin m → ℝ} {v : Fin n → ℝ} {x : Fin m → ℝ} {y : Fin n → ℝ} {t : ℝ}
    (hxFinite : K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal))
    (hxRefFinite :
      K (2 • u - x) v ≠ (⊤ : EReal) ∧ K (2 • u - x) v ≠ (⊥ : EReal))
    (hChecker :
      (K x y = (⊤ : EReal) ∧
          K (2 • u - x) y = (⊥ : EReal) ∧
          K (2 • u - x) (2 • v - y) = (⊤ : EReal) ∧
          K x (2 • v - y) = (⊥ : EReal)) ∨
        (K x y = (⊥ : EReal) ∧
          K (2 • u - x) y = (⊤ : EReal) ∧
          K (2 • u - x) (2 • v - y) = (⊥ : EReal) ∧
          K x (2 • v - y) = (⊤ : EReal)))
    (ht : 0 < t) (ht_le_one : t ≤ 1) :
    let yPlus : Fin n → ℝ := v + t • (y - v)
    let yMinus : Fin n → ℝ := v - t • (y - v)
    (K x yPlus = (⊤ : EReal) ∧
          K (2 • u - x) yPlus = (⊥ : EReal) ∧
          K (2 • u - x) yMinus = (⊤ : EReal) ∧
          K x yMinus = (⊥ : EReal)) ∨
        (K x yPlus = (⊥ : EReal) ∧
          K (2 • u - x) yPlus = (⊤ : EReal) ∧
          K (2 • u - x) yMinus = (⊥ : EReal) ∧
          K x yMinus = (⊤ : EReal)) := by
  let yPlus : Fin n → ℝ := v + t • (y - v)
  let yMinus : Fin n → ℝ := v - t • (y - v)
  have hyMinusEq : yMinus = v + t • ((2 • v - y) - v) := by
    -- The shrunk reflected point is the same short ray taken toward `2 • v - y`.
    ext j
    simp [yMinus, sub_eq_add_neg, two_smul]
    ring
  have hMid : (1 / 2 : ℝ) • yMinus + (1 / 2 : ℝ) • yPlus = v := by
    -- The two shrunken second-coordinate points stay symmetric around `v`.
    ext j
    simp [yPlus, yMinus, sub_eq_add_neg]
    ring
  rcases hChecker with hTop | hBot
  · rcases hTop with ⟨hxyTop, hxRefyBot, hxRefyRefTop, hxyRefBot⟩
    let gRef : (Fin n → ℝ) → EReal := K (2 • u - x)
    have hxRefyPlusBot : gRef yPlus = (⊥ : EReal) := by
      -- The `⊥` endpoint at `y` propagates down the short ray toward `v`.
      have hEndBot : gRef (v + (y - v)) = (⊥ : EReal) := by
        simpa [gRef] using hxRefyBot
      simpa [gRef, yPlus] using
        ERealConvex.eq_bot_on_short_ray
          (g := gRef) (c := v) (d := y - v) (t := t)
          (hConv := hK.2 (2 • u - x)) (hcFinite := hxRefFinite) ht ht_le_one hEndBot
    let g : (Fin n → ℝ) → EReal := K x
    have hxyMinusBot : g yMinus = (⊥ : EReal) := by
      -- The reflected `⊥` endpoint contracts in the same way.
      have hEndBot : g (v + ((2 • v - y) - v)) = (⊥ : EReal) := by
        simpa [g, sub_eq_add_neg, two_smul] using hxyRefBot
      simpa [g, hyMinusEq] using
        ERealConvex.eq_bot_on_short_ray
          (g := g) (c := v) (d := (2 • v - y) - v) (t := t)
          (hConv := hK.2 x) (hcFinite := hxFinite) ht ht_le_one hEndBot
    have hxyPlusTop : K x yPlus = (⊤ : EReal) := by
      -- Once the lower reflected corner is `⊥`, midpoint finiteness forces the opposite corner to
      -- stay `⊤`.
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := g) (x := yMinus) (y := yPlus) (m := v)
        (hConv := hK.2 x) (hMid := hMid) (hmNeBot := hxFinite.2) (hxBot := hxyMinusBot)
      simpa [g] using this
    have hxRefyMinusTop : K (2 • u - x) yMinus = (⊤ : EReal) := by
      -- The same midpoint argument on the reflected first-coordinate slice recovers the final
      -- `⊤` corner.
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := gRef) (x := yPlus) (y := yMinus) (m := v)
        (hConv := hK.2 (2 • u - x)) (hMid := by simpa [add_comm] using hMid)
        (hmNeBot := hxRefFinite.2) (hxBot := hxRefyPlusBot)
      simpa [gRef] using this
    exact Or.inl ⟨hxyPlusTop, by simpa [gRef] using hxRefyPlusBot, hxRefyMinusTop,
      by simpa [g] using hxyMinusBot⟩
  · rcases hBot with ⟨hxyBot, hxRefyTop, hxRefyRefBot, hxyRefTop⟩
    let g : (Fin n → ℝ) → EReal := K x
    have hxyPlusBot : g yPlus = (⊥ : EReal) := by
      -- In the bottom-corner branch the short ray starts from `K x y = ⊥`.
      have hEndBot : g (v + (y - v)) = (⊥ : EReal) := by
        simpa [g] using hxyBot
      simpa [g, yPlus] using
        ERealConvex.eq_bot_on_short_ray
          (g := g) (c := v) (d := y - v) (t := t)
          (hConv := hK.2 x) (hcFinite := hxFinite) ht ht_le_one hEndBot
    let gRef : (Fin n → ℝ) → EReal := K (2 • u - x)
    have hxRefyMinusBot : gRef yMinus = (⊥ : EReal) := by
      -- The reflected bottom endpoint behaves symmetrically.
      have hEndBot : gRef (v + ((2 • v - y) - v)) = (⊥ : EReal) := by
        simpa [gRef, sub_eq_add_neg, two_smul] using hxRefyRefBot
      simpa [gRef, hyMinusEq] using
        ERealConvex.eq_bot_on_short_ray
          (g := gRef) (c := v) (d := (2 • v - y) - v) (t := t)
          (hConv := hK.2 (2 • u - x)) (hcFinite := hxRefFinite) ht ht_le_one hEndBot
    have hxRefyPlusTop : K (2 • u - x) yPlus = (⊤ : EReal) := by
      -- Midpoint finiteness across the reflected pair recovers the top corner.
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := gRef) (x := yMinus) (y := yPlus) (m := v)
        (hConv := hK.2 (2 • u - x)) (hMid := hMid) (hmNeBot := hxRefFinite.2)
        (hxBot := hxRefyMinusBot)
      simpa [gRef] using this
    have hxyMinusTop : K x yMinus = (⊤ : EReal) := by
      -- The non-reflected slice closes the second branch in the same way.
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := g) (x := yPlus) (y := yMinus) (m := v)
        (hConv := hK.2 x) (hMid := by simpa [add_comm] using hMid)
        (hmNeBot := hxFinite.2) (hxBot := hxyPlusBot)
      simpa [g] using this
    exact Or.inr ⟨by simpa [g] using hxyPlusBot, hxRefyPlusTop,
      by simpa [gRef] using hxRefyMinusBot, hxyMinusTop⟩

/-- Shrinking a reflected checkerboard by a positive step at most one in the first
coordinate preserves its alternating `⊤/⊥` pattern when the two first slices are
concave and finite at their centers, under global slice convexity and concavity. -/
theorem checkerboard_shrink_first
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : (∀ b, ConvexFunction (fun a => -K a b)) ∧
      (∀ a, ConvexFunction (K a)))
    {u : Fin m → ℝ} {x : Fin m → ℝ} {yPlus yMinus : Fin n → ℝ} {s : ℝ}
    (hyPlusFinite : K u yPlus ≠ (⊤ : EReal) ∧ K u yPlus ≠ (⊥ : EReal))
    (hyMinusFinite : K u yMinus ≠ (⊤ : EReal) ∧ K u yMinus ≠ (⊥ : EReal))
    (hChecker :
      (K x yPlus = (⊤ : EReal) ∧
          K (2 • u - x) yPlus = (⊥ : EReal) ∧
          K (2 • u - x) yMinus = (⊤ : EReal) ∧
          K x yMinus = (⊥ : EReal)) ∨
        (K x yPlus = (⊥ : EReal) ∧
          K (2 • u - x) yPlus = (⊤ : EReal) ∧
          K (2 • u - x) yMinus = (⊥ : EReal) ∧
          K x yMinus = (⊤ : EReal)))
    (hs : 0 < s) (hs_le_one : s ≤ 1) :
    let xPlus : Fin m → ℝ := u + s • (x - u)
    let xMinus : Fin m → ℝ := u - s • (x - u)
    (K xPlus yPlus = (⊤ : EReal) ∧
          K xMinus yPlus = (⊥ : EReal) ∧
          K xMinus yMinus = (⊤ : EReal) ∧
          K xPlus yMinus = (⊥ : EReal)) ∨
        (K xPlus yPlus = (⊥ : EReal) ∧
          K xMinus yPlus = (⊤ : EReal) ∧
          K xMinus yMinus = (⊥ : EReal) ∧
          K xPlus yMinus = (⊤ : EReal)) := by
  let xPlus : Fin m → ℝ := u + s • (x - u)
  let xMinus : Fin m → ℝ := u - s • (x - u)
  have hxMinusEq : xMinus = u + s • ((2 • u - x) - u) := by
    -- The shrunk reflected first-coordinate point is the same short ray toward `2 • u - x`.
    ext i
    simp [xMinus, sub_eq_add_neg, two_smul]
    ring
  have hMid : (1 / 2 : ℝ) • xPlus + (1 / 2 : ℝ) • xMinus = u := by
    -- The two shrunken first-coordinate points stay symmetric around `u`.
    ext i
    simp [xPlus, xMinus, sub_eq_add_neg]
    ring
  rcases hChecker with hTop | hBot
  · rcases hTop with ⟨hxyPlusTop, hxRefyPlusBot, hxRefyMinusTop, hxyMinusBot⟩
    let gPlus : (Fin m → ℝ) → EReal := fun z => -K z yPlus
    have hxPlusTop : K xPlus yPlus = (⊤ : EReal) := by
      -- The top endpoint on the `yPlus` slice propagates inward through the reflected convex
      -- function `z ↦ -K z yPlus`.
      have hEndBot : gPlus (u + (x - u)) = (⊥ : EReal) := by
        simpa [gPlus] using hxyPlusTop
      have hxPlusBot :
          gPlus xPlus = (⊥ : EReal) := by
        simpa [gPlus, xPlus] using
          ERealConvex.eq_bot_on_short_ray
            (g := gPlus) (c := u) (d := x - u) (t := s)
            (hConv := hK.1 yPlus)
            (hcFinite := by
              exact ⟨by simpa [gPlus] using hyPlusFinite.2, by simpa [gPlus] using hyPlusFinite.1⟩)
            hs hs_le_one hEndBot
      simpa [gPlus] using hxPlusBot
    have hxMinusBot : K xMinus yPlus = (⊥ : EReal) := by
      -- Midpoint finiteness across the `yPlus` slice recovers the opposite lower corner.
      have hxPlusBot : gPlus xPlus = (⊥ : EReal) := by
        simpa [gPlus] using hxPlusTop
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := gPlus) (x := xPlus) (y := xMinus) (m := u)
        (hConv := hK.1 yPlus) (hMid := hMid)
        (hmNeBot := by simpa [gPlus] using hyPlusFinite.1) (hxBot := hxPlusBot)
      simpa [gPlus] using this
    let gMinus : (Fin m → ℝ) → EReal := fun z => -K z yMinus
    have hxMinusTop : K xMinus yMinus = (⊤ : EReal) := by
      -- The reflected top endpoint on the `yMinus` slice contracts from `2 • u - x`.
      have hEndBot : gMinus (u + ((2 • u - x) - u)) = (⊥ : EReal) := by
        simpa [gMinus, sub_eq_add_neg, two_smul] using hxRefyMinusTop
      have hxMinusBot :
          gMinus xMinus = (⊥ : EReal) := by
        simpa [gMinus, hxMinusEq] using
          ERealConvex.eq_bot_on_short_ray
            (g := gMinus) (c := u) (d := (2 • u - x) - u) (t := s)
            (hConv := hK.1 yMinus)
            (hcFinite := by
              exact ⟨by simpa [gMinus] using hyMinusFinite.2,
                by simpa [gMinus] using hyMinusFinite.1⟩)
            hs hs_le_one hEndBot
      simpa [gMinus] using hxMinusBot
    have hxPlusBot' : K xPlus yMinus = (⊥ : EReal) := by
      -- The midpoint argument closes the second row of the checkerboard.
      have hxMinusBot : gMinus xMinus = (⊥ : EReal) := by
        simpa [gMinus] using hxMinusTop
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := gMinus) (x := xMinus) (y := xPlus) (m := u)
        (hConv := hK.1 yMinus) (hMid := by simpa [add_comm] using hMid)
        (hmNeBot := by simpa [gMinus] using hyMinusFinite.1) (hxBot := hxMinusBot)
      simpa [gMinus] using this
    exact Or.inl ⟨hxPlusTop, hxMinusBot, hxMinusTop, hxPlusBot'⟩
  · rcases hBot with ⟨hxyPlusBot, hxRefyPlusTop, hxRefyMinusBot, hxyMinusTop⟩
    let gPlus : (Fin m → ℝ) → EReal := fun z => -K z yPlus
    have hxPlusBot : K xPlus yPlus = (⊥ : EReal) := by
      -- In the bottom-corner branch the reflected top endpoint now lies at `2 • u - x`.
      have hEndBot : gPlus (u + ((2 • u - x) - u)) = (⊥ : EReal) := by
        simpa [gPlus, sub_eq_add_neg, two_smul] using hxRefyPlusTop
      have hxMinusTop :
          gPlus xMinus = (⊥ : EReal) := by
        simpa [gPlus, hxMinusEq] using
          ERealConvex.eq_bot_on_short_ray
            (g := gPlus) (c := u) (d := (2 • u - x) - u) (t := s)
            (hConv := hK.1 yPlus)
            (hcFinite := by
              exact ⟨by simpa [gPlus] using hyPlusFinite.2, by simpa [gPlus] using hyPlusFinite.1⟩)
            hs hs_le_one hEndBot
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := gPlus) (x := xMinus) (y := xPlus) (m := u)
        (hConv := hK.1 yPlus) (hMid := by simpa [add_comm] using hMid)
        (hmNeBot := by simpa [gPlus] using hyPlusFinite.1) (hxBot := hxMinusTop)
      simpa [gPlus] using this
    have hxMinusTop : K xMinus yPlus = (⊤ : EReal) := by
      -- The reflected top value itself already propagated to `xMinus`.
      let gPlus : (Fin m → ℝ) → EReal := fun z => -K z yPlus
      have hEndBot : gPlus (u + ((2 • u - x) - u)) = (⊥ : EReal) := by
        simpa [gPlus, sub_eq_add_neg, two_smul] using hxRefyPlusTop
      have hxMinusBot :
          gPlus xMinus = (⊥ : EReal) := by
        simpa [gPlus, hxMinusEq] using
          ERealConvex.eq_bot_on_short_ray
            (g := gPlus) (c := u) (d := (2 • u - x) - u) (t := s)
            (hConv := hK.1 yPlus)
            (hcFinite := by
              exact ⟨by simpa [gPlus] using hyPlusFinite.2, by simpa [gPlus] using hyPlusFinite.1⟩)
            hs hs_le_one hEndBot
      simpa [gPlus] using hxMinusBot
    let gMinus : (Fin m → ℝ) → EReal := fun z => -K z yMinus
    have hxMinusBot : K xMinus yMinus = (⊥ : EReal) := by
      -- The `⊥` endpoint at `x` on the `yMinus` row propagates directly to `xPlus`.
      have hEndBot : gMinus (u + (x - u)) = (⊥ : EReal) := by
        simpa [gMinus] using hxyMinusTop
      have hxPlusBot :
          gMinus xPlus = (⊥ : EReal) := by
        simpa [gMinus, xPlus] using
          ERealConvex.eq_bot_on_short_ray
            (g := gMinus) (c := u) (d := x - u) (t := s)
            (hConv := hK.1 yMinus)
            (hcFinite := by
              exact ⟨by simpa [gMinus] using hyMinusFinite.2,
                by simpa [gMinus] using hyMinusFinite.1⟩)
            hs hs_le_one hEndBot
      have := ERealConvex.eq_top_of_midpoint_ne_bot
        (g := gMinus) (x := xPlus) (y := xMinus) (m := u)
        (hConv := hK.1 yMinus) (hMid := hMid)
        (hmNeBot := by simpa [gMinus] using hyMinusFinite.1) (hxBot := hxPlusBot)
      simpa [gMinus] using this
    have hxPlusTop : K xPlus yMinus = (⊤ : EReal) := by
      -- The same short-ray propagation on the `yMinus` row keeps the top corner on the near side.
      let gMinus : (Fin m → ℝ) → EReal := fun z => -K z yMinus
      have hEndBot : gMinus (u + (x - u)) = (⊥ : EReal) := by
        simpa [gMinus] using hxyMinusTop
      have hxPlusBot :
          gMinus xPlus = (⊥ : EReal) := by
        simpa [gMinus, xPlus] using
          ERealConvex.eq_bot_on_short_ray
            (g := gMinus) (c := u) (d := x - u) (t := s)
            (hConv := hK.1 yMinus)
            (hcFinite := by
              exact ⟨by simpa [gMinus] using hyMinusFinite.2,
                by simpa [gMinus] using hyMinusFinite.1⟩)
            hs hs_le_one hEndBot
      simpa [gMinus] using hxPlusBot
    exact Or.inr ⟨hxPlusBot, hxMinusTop, hxMinusBot, hxPlusTop⟩

/-- An interior point of the joint finiteness domain of `K` lies in a product of open
convex neighborhoods on which `K` stays finite. -/
theorem finiteRectangle_of_mem_interior_finitenessDomain
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hInterior : (u, v) ∈ interior (saddleFinitenessDomain K)) :
    ∃ C : Set (Fin m → ℝ), ∃ D : Set (Fin n → ℝ),
      IsOpen C ∧ u ∈ C ∧ Convex ℝ C ∧
      IsOpen D ∧ v ∈ D ∧ Convex ℝ D ∧
          ∀ u' ∈ C, ∀ v' ∈ D, K u' v' ≠ (⊤ : EReal) ∧ K u' v' ≠ (⊥ : EReal) := by
  obtain ⟨ε, hε, hBallSubset⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInterior)
  let C : Set (Fin m → ℝ) := Metric.ball u ε
  let D : Set (Fin n → ℝ) := Metric.ball v ε
  refine ⟨C, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The first coordinate neighborhood is the open ball around `u`.
    simpa [C] using isOpen_ball
  · -- The center belongs to its positive-radius ball.
    simpa [C, Metric.mem_ball] using hε
  · -- Balls are convex in Euclidean spaces.
    simpa [C] using convex_ball u ε
  · -- The second coordinate neighborhood is the matching ball around `v`.
    simpa [D] using isOpen_ball
  · -- Its center also belongs to the ball.
    simpa [D, Metric.mem_ball] using hε
  · -- This ball is convex as well.
    simpa [D] using convex_ball v ε
  · intro u' hu' v' hv'
    -- Combine the two coordinate ball conditions into membership in the product ball around `(u,v)`.
    have huDist : dist u' u < ε := by
      simpa [C, Metric.mem_ball] using hu'
    have hvDist : dist v' v < ε := by
      simpa [D, Metric.mem_ball] using hv'
    have hPairMem : (u', v') ∈ Metric.ball (u, v) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt huDist hvDist
    -- The product ball was chosen inside the joint finiteness domain.
    exact hBallSubset hPairMem

/-- A finite neighborhood contains a product of open convex neighborhoods of the two
coordinates on which the kernel stays finite. -/
lemma FiniteNear.exists_open_convex_rectangle
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hNeighborhood : FiniteNear K u v) :
    ∃ C : Set (Fin m → ℝ), ∃ D : Set (Fin n → ℝ),
      IsOpen C ∧ u ∈ C ∧ Convex ℝ C ∧
        IsOpen D ∧ v ∈ D ∧ Convex ℝ D ∧
          ∀ u' ∈ C, ∀ v' ∈ D, K u' v' ≠ (⊤ : EReal) ∧ K u' v' ≠ (⊥ : EReal) :=
  finiteRectangle_of_mem_interior_finitenessDomain
    (by
      have hDomain : saddleFinitenessDomain K = finite_domain (Function.uncurry K) := by
        ext p
        exact mem_finite_domain_iff.symm
      rw [hDomain]
      exact finiteNear_iff_mem_interior_finite_domain.mp hNeighborhood)

end Bifunction
