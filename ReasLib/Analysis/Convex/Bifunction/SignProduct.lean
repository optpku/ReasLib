/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixed closures of the sign-product bifunction

The sign of the product of two real coordinates determines whether the bifunction
takes the value `+∞`, `0`, or `-∞`. The coordinate axes are its finite-value locus.

Applying the convex closure in the second variable and then the concave closure in
the first gives `+∞` at `(1, 1)`. The proposed formula gives `-∞` there, which
refutes the combined claim about the two mixed closures and the finiteness domain.
-/

@[expose] public section

/-- The sign-product saddle-function on `ℝ × ℝ`, represented on `Fin 1 → ℝ` coordinates. It
takes the value `+∞` when `uv > 0`, `0` when `uv = 0`, and `-∞` when `uv < 0`. -/
noncomputable def coordinateProductSignSaddle : ((Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal) :=
  fun u v =>
    if 0 < u 0 * v 0 then
      (⊤ : EReal)
    else if u 0 * v 0 = 0 then
      ((0 : ℝ) : EReal)
    else
      (⊥ : EReal)

namespace Bifunction

/-- The displayed upper-closure candidate is zero when the first coordinate `u 0` vanishes
and bottom elsewhere. -/
noncomputable def signProductUpperFormula : ((Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal) :=
  fun u _ =>
    if u 0 = 0 then
      ((0 : ℝ) : EReal)
    else
      (⊥ : EReal)

/-- The displayed lower-closure candidate is zero when the second coordinate `v 0` vanishes
and top elsewhere. -/
noncomputable def signProductLowerFormula : ((Fin 1 → ℝ) → (Fin 1 → ℝ) → EReal) :=
  fun _ v =>
    if v 0 = 0 then
      ((0 : ℝ) : EReal)
    else
      (⊤ : EReal)

/-- The union of the two coordinate axes, where the sign-product kernel takes finite values. -/
def coordinateAxes : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {p | p.1 0 = 0 ∨ p.2 0 = 0}

private lemma pos_coord_of_dist_lt_half
    (w : {w : Fin 1 → ℝ // ‖w - (fun _ : Fin 1 => (1 : ℝ))‖ < (1 / 2 : ℝ)}) :
    0 < w.1 0 := by
  have hAbs : |w.1 0 - 1| < (1 / 2 : ℝ) := by
    have h := (norm_le_pi_norm (w.1 - fun _ : Fin 1 => (1 : ℝ)) 0).trans_lt w.2
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
  linarith [(abs_lt.mp hAbs).1]

/-- For positive `u 0`, the second partial closure at `v = 1` is top because
a ball of radius one half stays in the positive-product branch. -/
private lemma signProduct_secondClosure_at_one
    {u : Fin 1 → ℝ} (hu : 0 < u 0) :
    convexClosureInSecond coordinateProductSignSaddle u (fun _ : Fin 1 => (1 : ℝ)) = (⊤ : EReal) := by
  -- One fixed radius is enough: every nearby second-variable point keeps the product positive.
  unfold convexClosureInSecond ERealFunction.ballInfEnvelope
  apply le_antisymm le_top
  let ε : {ε : ℝ // 0 < ε} := ⟨1 / 2, by norm_num⟩
  refine le_trans ?_
    (le_iSup
      (fun ε' : {ε' : ℝ // 0 < ε'} =>
        ⨅ w : {w : Fin 1 → ℝ // ‖w - (fun _ : Fin 1 => (1 : ℝ))‖ < ε'.1},
          coordinateProductSignSaddle u w.1)
      ε)
  refine le_iInf ?_
  intro w
  have hwPos : 0 < w.1 0 := pos_coord_of_dist_lt_half w
  have hProdPos : 0 < u 0 * w.1 0 := by positivity
  -- At every nearby second-variable point the defining branch is already `+∞`.
  simp [coordinateProductSignSaddle, hProdPos]

/-- The second partial closure is top at the two unit coordinates. -/
private lemma signProduct_secondClosure_one_one :
    convexClosureInSecond coordinateProductSignSaddle
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = (⊤ : EReal) := by
  -- Specialize the positive-first-coordinate computation to the center point `u = 1`.
  exact signProduct_secondClosure_at_one (by norm_num)

/-- The upper mixed closure of the sign-product kernel is top at `(1, 1)`: every
first-coordinate ball contains its center, where the second partial closure is top. -/
theorem signProduct_upperClosure_one_one :
    concaveClosureInFirst (convexClosureInSecond coordinateProductSignSaddle)
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = (⊤ : EReal) := by
  -- The center point `u = 1` lies in every first-variable ball around itself, and its inner
  -- second closure is already `+∞`.
  unfold concaveClosureInFirst ERealFunction.ballSupEnvelope
  apply le_antisymm le_top
  refine le_iInf ?_
  intro ε
  let witness : {w : Fin 1 → ℝ // ‖w - (fun _ : Fin 1 => (1 : ℝ))‖ < ε.1} :=
    ⟨fun _ : Fin 1 => (1 : ℝ), by simpa using ε.2⟩
  calc
    (⊤ : EReal) = convexClosureInSecond coordinateProductSignSaddle witness.1 (fun _ : Fin 1 => (1 : ℝ)) := by
      rw [signProduct_secondClosure_one_one]
    _ ≤
      ⨆ w : {w : Fin 1 → ℝ // ‖w - (fun _ : Fin 1 => (1 : ℝ))‖ < ε.1},
        convexClosureInSecond coordinateProductSignSaddle w.1 (fun _ : Fin 1 => (1 : ℝ)) :=
      le_iSup
        (fun w : {w : Fin 1 → ℝ // ‖w - (fun _ : Fin 1 => (1 : ℝ))‖ < ε.1} =>
          convexClosureInSecond coordinateProductSignSaddle w.1 (fun _ : Fin 1 => (1 : ℝ)))
        witness

/-- The displayed upper-closure candidate is bottom at the two unit coordinates. -/
private lemma signProduct_upperFormula_one_one :
    signProductUpperFormula
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = (⊥ : EReal) := by
  -- The `u ≠ 0` branch fires immediately at the positive point.
  simp [signProductUpperFormula]

/-- At `(1, 1)`, the upper mixed closure takes the value top and the displayed
upper-closure candidate takes the value bottom. -/
theorem signProduct_upperFormula_ne_at_one_one :
    concaveClosureInFirst (convexClosureInSecond coordinateProductSignSaddle)
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ≠
      signProductUpperFormula (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
  rw [signProduct_upperClosure_one_one, signProduct_upperFormula_one_one]
  exact top_ne_bot

/-- The proposed sign-product identities assert both mixed-closure formulas, agreement
exactly at the origin, and a finiteness locus equal to the axes but unequal to any product
of convex sets, under the concave-convex orientation. -/
def SignProductClosureClaim : Prop :=
  IsConcaveConvexOn Set.univ Set.univ coordinateProductSignSaddle ∧
    ∀ _ : IsConcaveConvexOn Set.univ Set.univ coordinateProductSignSaddle,
      concaveClosureInFirst (convexClosureInSecond coordinateProductSignSaddle) =
          signProductUpperFormula ∧
        convexClosureInSecond (concaveClosureInFirst coordinateProductSignSaddle) =
          signProductLowerFormula ∧
        (∀ u v,
          concaveClosureInFirst (convexClosureInSecond coordinateProductSignSaddle) u v =
              convexClosureInSecond (concaveClosureInFirst coordinateProductSignSaddle) u v ↔
            u 0 = 0 ∧ v 0 = 0) ∧
        saddleFinitenessDomain coordinateProductSignSaddle = coordinateAxes ∧
        ¬ ∃ A : Set (Fin 1 → ℝ), Convex ℝ A ∧
            ∃ B : Set (Fin 1 → ℝ), Convex ℝ B ∧
              saddleFinitenessDomain coordinateProductSignSaddle = A ×ˢ B

private lemma false_of_signProductClosureClaim (hClaim : SignProductClosureClaim) : False :=
  signProduct_upperFormula_ne_at_one_one
    (congrFun (congrFun ((hClaim.2 hClaim.1).1) (fun _ => 1)) (fun _ => 1))

/-- The sign-product closure claim fails at the two unit coordinates, where the upper mixed
closure and its proposed formula take opposite infinite values. -/
theorem not_signProductClosureClaim : ¬ SignProductClosureClaim :=
  false_of_signProductClosureClaim

end Bifunction
