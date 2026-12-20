/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.ConstMulAction
public import ReasLib.Topology.Covering.PathLifting
public import ReasLib.Topology.Covering.PathConnected

/-!
# Covering maps of the unit circle

The normalized Fourier character `x ↦ exp(2πix)` is a covering map from the real
line to the unit circle. A path starting at `1` lifts uniquely to a real path
starting at `0`. For a based loop the lifted endpoint is an integer, and this
integer determines the based homotopy class.

The module also proves that the Fourier character and each nonzero natural power
map on the circle are path-connected covering maps.
-/

public section

open scoped unitInterval

/-- The normalized Fourier character `x ↦ e^{2πix}` from `ℝ` to the unit circle is a covering
map. -/
theorem real_fourierChar_isCoveringMap : IsCoveringMap Real.fourierChar := by
  -- Multiplication by the nonzero factor `2 * π` is a homeomorphism of `ℝ`.
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let scale : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero (2 * Real.pi) h2pi
  have hchar : (Real.fourierChar : ℝ → Circle) = Circle.exp ∘ scale := by
    funext x
    change Real.fourierChar x = Circle.exp ((2 * Real.pi) • x)
    rw [Real.fourierChar_apply', smul_eq_mul]
  -- Transfer the covering property of the angle exponential along this homeomorphism.
  rw [hchar]
  exact Circle.isCoveringMap_exp.comp_homeomorph scale

/-- A path in the unit circle starting at `1` starts at the image of the base lift `0 : ℝ`
under `Real.fourierChar`. -/
theorem circle_path_start_eq_fourierChar_zero {y : Circle} (γ : Path (1 : Circle) y) :
    γ.toContinuousMap 0 = Real.fourierChar 0 := by
  simp [γ.source]

/-- Every path in the unit circle starting at `1` has a unique continuous lift to `ℝ`
through the normalized Fourier character, starting at `0`. -/
theorem Real.existsUnique_fourierChar_lift {y : Circle} (f : Path (1 : Circle) y) :
    ∃! g : C(I, ℝ), (Real.fourierChar ∘ g : I → Circle) = f ∧ g 0 = 0 :=
  real_fourierChar_isCoveringMap.existsUnique_liftPath f.toContinuousMap 0
    (circle_path_start_eq_fourierChar_zero f)

/-- Homotopic loops in the unit circle based at `1` have equal lifted endpoints under
`Real.fourierChar` when both canonical lifts start at `0` in `ℝ`. -/
theorem Real.fourierChar_lift_endpoint_eq_of_homotopic
    (γ₀ γ₁ : Path (1 : Circle) 1) (h : γ₀.Homotopic γ₁) :
    real_fourierChar_isCoveringMap.liftPath γ₀.toContinuousMap 0
        (circle_path_start_eq_fourierChar_zero γ₀) 1 =
      real_fourierChar_isCoveringMap.liftPath γ₁.toContinuousMap 0
        (circle_path_start_eq_fourierChar_zero γ₁) 1 := by
  obtain ⟨H⟩ := h
  exact real_fourierChar_isCoveringMap.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ 0
    (circle_path_start_eq_fourierChar_zero γ₀) (circle_path_start_eq_fourierChar_zero γ₁)

/-- The endpoint in the fiber over `1` of the lift of a based loop class in the unit circle
through the normalized Fourier character, starting at `0` in `ℝ`. -/
@[expose] noncomputable def Circle.fourierCharLiftEndpoint
    (γ : FundamentalGroup Circle (1 : Circle)) :
    Real.fourierChar ⁻¹' ({(1 : Circle)} : Set Circle) :=
  real_fourierChar_isCoveringMap.monodromy (FundamentalGroup.toPath γ)
    ⟨0, AddChar.map_zero_eq_one Real.fourierChar⟩

/-- The lift index of a based loop class in the unit circle is the integer floor of its
lifted endpoint through the normalized Fourier character, starting at `0`. -/
@[expose] noncomputable def circleFundamentalGroupLiftIndex
    (γ : FundamentalGroup Circle (1 : Circle)) : ℤ :=
  Int.floor (Circle.fourierCharLiftEndpoint γ : ℝ)

/-- A point of the fiber of the normalized Fourier character over `1` is an integer,
so the real cast of its floor recovers it exactly. -/
theorem Real.floor_eq_self_of_mem_fourierChar_unit_fiber (x : ℝ)
    (hx : x ∈ Real.fourierChar ⁻¹' ({(1 : Circle)} : Set Circle)) :
    ((Int.floor x : ℤ) : ℝ) = x := by
  apply (Int.floor_eq_self_iff_mem x).2
  rw [Set.mem_preimage, Set.mem_singleton_iff, Real.fourierChar_apply'] at hx
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hx
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_comm (n : ℝ) (2 * Real.pi)] at hn
  exact ⟨n, (mul_left_cancel₀ h2pi hn).symm⟩

/-- On a based loop class given by a representative, the Fourier-character lift endpoint
is the time-`1` value of the representative's lift starting at `0`. -/
theorem Circle.fourierCharLiftEndpoint_spec (γ : Path (1 : Circle) 1) :
    (Circle.fourierCharLiftEndpoint (FundamentalGroup.fromPath ⟦γ⟧) : ℝ) =
      real_fourierChar_isCoveringMap.liftPath γ.toContinuousMap 0
        (circle_path_start_eq_fourierChar_zero γ) 1 := by
  rfl

/-- The real cast of a based loop class's lift index equals the time-`1` value of the
representative's Fourier-character lift starting at `0`. -/
theorem circleFundamentalGroupLiftIndex_spec (γ : Path (1 : Circle) 1) :
    ((circleFundamentalGroupLiftIndex (FundamentalGroup.fromPath ⟦γ⟧) : ℤ) : ℝ) =
      real_fourierChar_isCoveringMap.liftPath γ.toContinuousMap 0
        (circle_path_start_eq_fourierChar_zero γ) 1 := by
  unfold circleFundamentalGroupLiftIndex
  calc
    _ = (Circle.fourierCharLiftEndpoint (FundamentalGroup.fromPath ⟦γ⟧) : ℝ) :=
      Real.floor_eq_self_of_mem_fourierChar_unit_fiber _
        (Circle.fourierCharLiftEndpoint (FundamentalGroup.fromPath ⟦γ⟧)).2
    _ = _ := Circle.fourierCharLiftEndpoint_spec γ

/-- The integer endpoint index of loops in the unit circle based at `1`, obtained by lifting
through the normalized Fourier character starting at `0`, determines the loop homotopy class. -/
theorem circleFundamentalGroupLiftIndex_injective :
    Function.Injective circleFundamentalGroupLiftIndex := by
  intro γ₀ γ₁ h
  refine congrArg (FundamentalGroup.fromPath (x := (1 : Circle)))
    (show FundamentalGroup.toPath γ₀ = FundamentalGroup.toPath γ₁ from ?_)
  refine real_fourierChar_isCoveringMap.monodromy_injective_of_simplyConnected
    (e := ⟨0, AddChar.map_zero_eq_one Real.fourierChar⟩) ?_
  change Circle.fourierCharLiftEndpoint γ₀ = Circle.fourierCharLiftEndpoint γ₁
  apply Subtype.ext
  calc
    _ = ((circleFundamentalGroupLiftIndex γ₀ : ℤ) : ℝ) :=
      (Real.floor_eq_self_of_mem_fourierChar_unit_fiber _
        (Circle.fourierCharLiftEndpoint γ₀).2).symm
    _ = ((circleFundamentalGroupLiftIndex γ₁ : ℤ) : ℝ) :=
      congrArg (fun n : ℤ ↦ (n : ℝ)) h
    _ = _ := Real.floor_eq_self_of_mem_fourierChar_unit_fiber _
      (Circle.fourierCharLiftEndpoint γ₁).2

/-- The Euclidean charts of the circle give it a basis of path-connected neighborhoods. -/
private instance Circle.locallyPathConnectedSpace : LocallyPathConnectedSpace Circle :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle

/-- The normalized Fourier character `x ↦ e^{2πix}` from `ℝ` to the unit circle is a
path-connected covering map. -/
theorem real_fourierChar_isPathConnectedCoveringMap :
    IsPathConnectedCoveringMap Real.fourierChar := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsurjExp : Function.Surjective Circle.exp := by
    intro z
    rcases Circle.surjOn_exp_neg_pi_pi (by simp : z ∈ (Set.univ : Set Circle)) with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let scale : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero (2 * Real.pi) h2pi
  have hsurj : Function.Surjective Real.fourierChar := by
    intro z
    obtain ⟨x, hx⟩ := hsurjExp.comp scale.surjective z
    refine ⟨x, ?_⟩
    change Circle.exp ((2 * Real.pi) • x) = z at hx
    rwa [Real.fourierChar_apply', ← smul_eq_mul]
  exact real_fourierChar_isCoveringMap.isPathConnectedCoveringMap hsurj

namespace Circle

/-- The natural power map `z ↦ z ^ n` on the circle is a covering map for `n ≠ 0`. -/
theorem isCoveringMap_npow (n : ℕ) (hn : n ≠ 0) :
    IsCoveringMap ((· ^ n) : Circle → Circle) :=
  (@isQuotientCoveringMap_npow n ⟨hn⟩).isCoveringMap

/-- The natural power map `z ↦ z ^ n` on the circle is a path-connected covering map for
`n ≠ 0`. -/
theorem isPathConnectedCoveringMap_npow (n : ℕ) (hn : n ≠ 0) :
    IsPathConnectedCoveringMap ((· ^ n) : Circle → Circle) :=
  (isCoveringMap_npow n hn).isPathConnectedCoveringMap
    (@isQuotientCoveringMap_npow n ⟨hn⟩).surjective

end Circle
