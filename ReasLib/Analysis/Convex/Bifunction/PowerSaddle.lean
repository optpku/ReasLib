/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.Bifunction.SaddleFunction
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.NormNum

/-!
# The power kernel on the unit square

On the open unit square, the kernel `(u, v) ↦ u^v` is concave in the base and
convex in the exponent. Its upper simple extension to the whole plane fails both
global saddle orientations. The module also defines the extended-real formulas
for the upper and lower closures. The formulas agree away from the origin and
take the values `1` and `0`, respectively, at the origin.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 34.
-/

@[expose] public section

open scoped Classical

/-- Membership in the open unit interval for a vector in `Fin 1 → ℝ`. -/
def InOpenUnitInterval (x : Fin 1 → ℝ) : Prop :=
  0 < x 0 ∧ x 0 < 1

/-- Membership in the closed unit interval for a vector in `Fin 1 → ℝ`. -/
def InClosedUnitInterval (x : Fin 1 → ℝ) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 1

/-- The one-dimensional power kernel `(u, v) ↦ u^v`, written on `Fin 1 → ℝ` coordinates. -/
noncomputable def oneDimensionalPowerKernel (u v : Fin 1 → ℝ) : EReal :=
  ((Real.rpow (u 0) (v 0) : ℝ) : EReal)

/-- The saddle-function `K(u, v) = u^v` on the open unit square, represented on all of `ℝ × ℝ`
by the upper simple-extension convention for concave-convex saddle-functions. -/
noncomputable def openUnitSquarePowerSaddle : (Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal :=
  fun u v ↦
    if InOpenUnitInterval v then
      if InOpenUnitInterval u then oneDimensionalPowerKernel u v else ⊥
    else
      ⊤

/-- The explicit upper-closure formula for the open-square power saddle-function. -/
noncomputable def openUnitSquarePowerUpperClosureFormula : (Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal :=
  fun u v ↦
    if u 0 = 0 ∧ v 0 = 0 then
      ((1 : ℝ) : EReal)
    else if InClosedUnitInterval v then
      if InClosedUnitInterval u then oneDimensionalPowerKernel u v else ⊥
    else
      ⊤

/-- The explicit lower-closure formula for the open-square power saddle-function. -/
noncomputable def openUnitSquarePowerLowerClosureFormula : (Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal :=
  fun u v ↦
    if u 0 = 0 ∧ v 0 = 0 then
      ((0 : ℝ) : EReal)
    else if InClosedUnitInterval v then
      if InClosedUnitInterval u then oneDimensionalPowerKernel u v else ⊥
    else
      ⊤

namespace Bifunction

/-- Evaluation at coordinate zero pulls the convex open unit interval back to a convex
set of one-dimensional real vectors. -/
theorem convex_openUnitInterval : Convex ℝ {u : Fin 1 → ℝ | InOpenUnitInterval u} := by
  intro x hx y hy a b ha hb hab
  have hxy : a * x 0 + b * y 0 ∈ Set.Ioo (0 : ℝ) 1 :=
    (convex_Ioo (0 : ℝ) 1) hx hy ha hb hab
  simpa [InOpenUnitInterval, smul_eq_mul] using hxy

/-- The open unit interval in one-dimensional coordinates contains the constant half vector. -/
theorem openUnitInterval_nonempty :
    ({u : Fin 1 → ℝ | InOpenUnitInterval u} : Set (Fin 1 → ℝ)).Nonempty := by
  refine ⟨fun _ => (1 / 2 : ℝ), ?_⟩
  norm_num [InOpenUnitInterval]

/-- On the open unit square, the real power kernel is concave in the base and convex
in the exponent. -/
theorem oneDimensionalPowerKernel_isConcaveConvexOn :
    IsConcaveConvexOn
      {u : Fin 1 → ℝ | InOpenUnitInterval u}
      {v : Fin 1 → ℝ | InOpenUnitInterval v}
      oneDimensionalPowerKernel := by
  constructor
  · intro v hv x y hx hy a b ha hb hab _hxy
    -- Pass to the unique coordinate, where `t ↦ t^(v 0)` is concave on `[0, ∞)` because
    -- `v 0 ∈ [0,1]`.
    have hv0 : 0 ≤ v 0 := le_of_lt hv.1
    have hv1 : v 0 ≤ 1 := le_of_lt hv.2
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ (v 0)) :=
      Real.concaveOn_rpow hv0 hv1
    have hxIci : x 0 ∈ Set.Ici (0 : ℝ) := hx.1.le
    have hyIci : y 0 ∈ Set.Ici (0 : ℝ) := hy.1.le
    have hineqReal :
        a * (x 0) ^ (v 0) + b * (y 0) ^ (v 0) ≤ (a * x 0 + b * y 0) ^ (v 0) := by
      simpa [smul_eq_mul] using hconc.2 hxIci hyIci ha hb hab
    -- Lift the scalar Jensen inequality from `ℝ` to `EReal`.
    have hineqE :
        (((a * (x 0) ^ (v 0) + b * (y 0) ^ (v 0) : ℝ)) : EReal) ≤
          (((a * x 0 + b * y 0) ^ (v 0) : ℝ) : EReal) :=
      (EReal.coe_le_coe_iff).2 hineqReal
    simpa [oneDimensionalPowerKernel, smul_eq_mul, Pi.smul_apply, EReal.coe_add, EReal.coe_mul,
      add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hineqE
  · intro u hu x y _hx _hy a b ha hb hab _hxy
    -- For fixed positive base `u 0`, the scalar function `t ↦ (u 0)^t` is convex on `ℝ`.
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => (u 0) ^ t) :=
      convexOn_rpow_left hu.1
    have hineqReal :
        (u 0) ^ (a * x 0 + b * y 0) ≤
          a * (u 0) ^ (x 0) + b * (u 0) ^ (y 0) := by
      simpa [smul_eq_mul] using
        hconv.2 (by simp) (by simp) ha hb hab
    -- Lift the scalar convexity inequality from `ℝ` to `EReal`.
    have hineqE :
        ((((u 0) ^ (a * x 0 + b * y 0) : ℝ)) : EReal) ≤
          (((a * (u 0) ^ (x 0) + b * (u 0) ^ (y 0) : ℝ)) : EReal) :=
      (EReal.coe_le_coe_iff).2 hineqReal
    simpa [oneDimensionalPowerKernel, smul_eq_mul, Pi.smul_apply, EReal.coe_add, EReal.coe_mul,
      add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using hineqE

private theorem powerSecondSection_not_concave_at_half :
    ¬ ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin 1 → ℝ))
      (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (1 / 2 : ℝ)) v) := by
  intro hConc
  let x : Fin 1 → ℝ := fun _ => (-1 / 4 : ℝ)
  let y : Fin 1 → ℝ := fun _ => (7 / 4 : ℝ)
  let a : ℝ := 1 / 2
  let b : ℝ := 1 / 2
  have hx : x ∈ (Set.univ : Set (Fin 1 → ℝ)) := by
    simp
  have hy : y ∈ (Set.univ : Set (Fin 1 → ℝ)) := by
    simp
  have ha : 0 ≤ a := by
    norm_num [a]
  have hb : 0 ≤ b := by
    norm_num [b]
  have hab : a + b = 1 := by
    norm_num [a, b]
  have hxy : a • x + b • y ∈ (Set.univ : Set (Fin 1 → ℝ)) := by
    simp
  -- Apply the global concavity inequality to the chosen second-variable section.
  have hIneq := hConc (x := x) (y := y) hx hy ha hb hab hxy
  have hxNotOpen : ¬ InOpenUnitInterval x := by
    dsimp [x, InOpenUnitInterval]
    norm_num
  have hyNotOpen : ¬ InOpenUnitInterval y := by
    dsimp [y, InOpenUnitInterval]
    norm_num
  have huOpen : InOpenUnitInterval (fun _ : Fin 1 => (1 / 2 : ℝ)) := by
    dsimp [InOpenUnitInterval]
    constructor <;> norm_num
  have hxyOpen : InOpenUnitInterval (a • x + b • y) := by
    dsimp [a, b, x, y, InOpenUnitInterval]
    constructor <;> norm_num
  have hLeft :
      ((a : EReal) * (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (1 / 2 : ℝ)) v) x +
        (b : EReal) * (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (1 / 2 : ℝ)) v) y) =
        ⊤ := by
    have haPos : 0 < a := by
      norm_num [a]
    have hbPos : 0 < b := by
      norm_num [b]
    have hxVal :
        (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (1 / 2 : ℝ)) v) x = ⊤ := by
      -- Both endpoints lie outside `(0, 1)`, so the upper simple extension is already `⊤`.
      simp [openUnitSquarePowerSaddle, hxNotOpen]
    have hyVal :
        (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (1 / 2 : ℝ)) v) y = ⊤ := by
      simp [openUnitSquarePowerSaddle, hyNotOpen]
    -- Positive weights preserve `⊤`, so the Jensen left-hand side stays `⊤`.
    rw [hxVal, hyVal]
    simp [EReal.coe_mul_top_of_pos haPos, EReal.coe_mul_top_of_pos hbPos]
  have hRight :
      (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (1 / 2 : ℝ)) v) (a • x + b • y) =
        oneDimensionalPowerKernel (fun _ : Fin 1 => (1 / 2 : ℝ)) (a • x + b • y) := by
    -- The midpoint falls back inside `(0, 1)`, so the section takes the finite power-kernel value.
    simp only [openUnitSquarePowerSaddle, if_pos hxyOpen, if_pos huOpen]
  rw [hLeft, hRight] at hIneq
  simp [oneDimensionalPowerKernel] at hIneq

/-- The upper simple extension of the open-square power kernel fails global
convexity-concavity because its second section at base one-half is not concave. -/
theorem openUnitSquarePowerSaddle_not_convexConcave :
    ¬ IsConvexConcaveOn Set.univ Set.univ openUnitSquarePowerSaddle := by
  intro h
  exact powerSecondSection_not_concave_at_half (h.2 (fun _ => (1 / 2 : ℝ)) (Set.mem_univ _))

private theorem powerSecondSection_not_convex_at_two :
    ¬ ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin 1 → ℝ))
      (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (2 : ℝ)) v) := by
  intro hConv
  let x : Fin 1 → ℝ := fun _ => (1 / 2 : ℝ)
  let y : Fin 1 → ℝ := fun _ => (2 : ℝ)
  let a : ℝ := 1 / 2
  let b : ℝ := 1 / 2
  have hx : x ∈ (Set.univ : Set (Fin 1 → ℝ)) := by
    simp
  have hy : y ∈ (Set.univ : Set (Fin 1 → ℝ)) := by
    simp
  have ha : 0 ≤ a := by
    norm_num [a]
  have hb : 0 ≤ b := by
    norm_num [b]
  have hab : a + b = 1 := by
    norm_num [a, b]
  have hxy : a • x + b • y ∈ (Set.univ : Set (Fin 1 → ℝ)) := by
    simp
  -- Evaluate Jensen's inequality on one open point and one off-domain point.
  have hIneq := hConv (x := x) (y := y) hx hy ha hb hab hxy
  have hUNotOpen : ¬ InOpenUnitInterval (fun _ : Fin 1 => (2 : ℝ)) := by
    simp [InOpenUnitInterval]
  have hxOpen : InOpenUnitInterval x := by
    dsimp [x, InOpenUnitInterval]
    constructor <;> norm_num
  have hyNotOpen : ¬ InOpenUnitInterval y := by
    dsimp [y, InOpenUnitInterval]
    norm_num
  have hxyNotOpen : ¬ InOpenUnitInterval (a • x + b • y) := by
    dsimp [a, b, x, y, InOpenUnitInterval]
    norm_num
  have hLeft :
      (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (2 : ℝ)) v) (a • x + b • y) = ⊤ := by
    -- The midpoint already leaves `(0,1)`, so the section takes the off-domain value `⊤`.
    simp [openUnitSquarePowerSaddle, hxyNotOpen]
  have hRight :
      ((a : EReal) * (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (2 : ℝ)) v) x +
        (b : EReal) * (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (2 : ℝ)) v) y) = ⊥ := by
    have haPos : 0 < a := by
      norm_num [a]
    have hxVal :
        (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (2 : ℝ)) v) x = ⊥ := by
      -- At the open point `x = 1/2`, the off-domain first variable forces the value `⊥`.
      simp [openUnitSquarePowerSaddle, hxOpen, hUNotOpen]
    have hyVal :
        (fun v => openUnitSquarePowerSaddle (fun _ : Fin 1 => (2 : ℝ)) v) y = ⊤ := by
      -- At the off-domain point `y = 2`, the second variable branch is already `⊤`.
      simp [openUnitSquarePowerSaddle, hyNotOpen]
    -- The weighted sum collapses to `⊥`, contradicting the required upper bound for `⊤`.
    rw [hxVal, hyVal, EReal.coe_mul_bot_of_pos haPos, EReal.bot_add]
  rw [hLeft, hRight] at hIneq
  simp at hIneq

/-- The upper simple extension of the open-square power kernel has neither global saddle
orientation. Its second section at base two fails convexity and the section at base
one-half fails concavity. -/
theorem openUnitSquarePowerSaddle_not_saddle :
    ¬ IsSaddleFunctionOn Set.univ Set.univ openUnitSquarePowerSaddle := by
  rintro (h | h)
  · exact powerSecondSection_not_convex_at_two (h.2 (fun _ => (2 : ℝ)) (Set.mem_univ _))
  · exact openUnitSquarePowerSaddle_not_convexConcave h

/-- The upper simple extension on the open unit square agrees with the explicit power formula
with its two infinite branches. -/
theorem upperSimpleExtension_powerKernel_eq :
    upperSimpleExtension
      {u : Fin 1 → ℝ | InOpenUnitInterval u}
      {v : Fin 1 → ℝ | InOpenUnitInterval v}
      oneDimensionalPowerKernel =
      openUnitSquarePowerSaddle := by
  funext u v
  by_cases hv : InOpenUnitInterval v <;> by_cases hu : InOpenUnitInterval u <;>
    simp [upperSimpleExtension, openUnitSquarePowerSaddle, hv, hu]

/-- The upper simple extension of the power kernel from the open unit square is not a global
saddle function. -/
theorem upperSimpleExtension_powerKernel_not_saddle :
    ¬ IsSaddleFunctionOn (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 1 → ℝ))
      (upperSimpleExtension
        {u : Fin 1 → ℝ | InOpenUnitInterval u}
        {v : Fin 1 → ℝ | InOpenUnitInterval v}
        oneDimensionalPowerKernel) := by
  rw [upperSimpleExtension_powerKernel_eq]
  exact openUnitSquarePowerSaddle_not_saddle

end Bifunction
