/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.FourierOperators

/-!
# State signals for initialized ADMM

The real residual, point, multiplier and normal signals are formed from
zero-padded differences and delays of the state histories. Discounted
square summability of the histories passes to these signals. Their
discounted bilateral embeddings agree coordinatewise with the corresponding
operators on square-summable complex sequences.
-/

@[expose] public section

namespace ADMM.UnitCircle.Initialized

open Supply Fourier

noncomputable section

/-- The real residual obtained by extending the actual state by zero before its first term. -/
def auxResidual {m : ℕ} (w : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ :=
  w - zeroDelay w 1

/-- The zero-padded real point signal adds the residual of `w` to `η` at block zero and equals `η` at block one. -/
def auxPoint {m : ℕ} (η w : ℕ → Fin m → ℝ) (b : Fin 2) : ℕ → Fin m → ℝ :=
  if b = 0 then η + auxResidual w else η

/-- The real multiplier signal adds `γ - 1` times the one-step zero-padded delay of `w` to `w`. -/
def auxMultiplier {m : ℕ} (γ : ℝ) (w : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ :=
  w + (γ - 1) • zeroDelay w 1

/-- The real normal signal is the negative zero-padded first difference of `η` minus
the multiplier at block zero, and equals the multiplier at block one. -/
def auxNormal {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ) (b : Fin 2) : ℕ → Fin m → ℝ :=
  if b = 0 then -(η - zeroDelay η 1) - auxMultiplier γ w else auxMultiplier γ w

/-- The zero-padded first difference of a discounted square-summable state is discounted square-summable. -/
theorem auxResidual_summable {m : ℕ} {α : ℝ} {w : ℕ → Fin m → ℝ}
    (hw : SquareSummable α w) : SquareSummable α (auxResidual w) :=
  hw.sub (hw.zeroDelay 1)

/-- If both state histories are discounted square-summable, so is the real point signal in each block. -/
theorem auxPoint_summable {m : ℕ} {α : ℝ} {η w : ℕ → Fin m → ℝ}
    (hη : SquareSummable α η) (hw : SquareSummable α w) (b : Fin 2) :
    SquareSummable α (auxPoint η w b) := by
  by_cases hb : b = 0
  · simpa only [auxPoint, ite_eq_left hb] using hη.add (auxResidual_summable hw)
  · simpa only [auxPoint, ite_eq_right hb] using hη

/-- The real multiplier signal of a discounted square-summable state is discounted square-summable. -/
theorem auxMultiplier_summable {m : ℕ} {α : ℝ} {w : ℕ → Fin m → ℝ}
    (hw : SquareSummable α w) (γ : ℝ) : SquareSummable α (auxMultiplier γ w) :=
  hw.add ((hw.zeroDelay 1).smul (γ - 1))

/-- If both state histories are discounted square-summable, so is the real normal signal in each block. -/
theorem auxNormal_summable {m : ℕ} {α : ℝ} {η w : ℕ → Fin m → ℝ}
    (hη : SquareSummable α η) (hw : SquareSummable α w) (γ : ℝ) (b : Fin 2) :
    SquareSummable α (auxNormal γ η w b) := by
  by_cases hb : b = 0
  · simpa only [auxNormal, ite_eq_left hb] using
      (hη.sub (hη.zeroDelay 1)).neg.sub (auxMultiplier_summable hw γ)
  · simpa only [auxNormal, ite_eq_right hb] using auxMultiplier_summable hw γ

/-- The discounted bilateral embedding of the real multiplier is the bilateral
multiplier-normal operator applied to the embedded state coordinate. -/
theorem complexLp_auxMultiplier {m : ℕ} (α γ : ℝ) (w : ℕ → Fin m → ℝ)
    (hw : SquareSummable α w) (a : Fin m) :
    complexLp α (auxMultiplier γ w) (auxMultiplier_summable hw γ) a =
      multiplierNormal α γ (complexLp α w hw a) := by
  change complexLp α (w + (γ - 1) • zeroDelay w 1)
    (hw.add ((hw.zeroDelay 1).smul (γ - 1))) a = _
  rw [complexLp_add α w ((γ - 1) • zeroDelay w 1) hw ((hw.zeroDelay 1).smul (γ - 1)) a,
    complexLp_smul α (γ - 1) (zeroDelay w 1) (hw.zeroDelay 1) a,
    complexLp_zeroDelay α w hw 1 a]
  simp only [pow_one, smul_smul, multiplierNormal, Complex.ofReal_mul, Int.natCast_one]

/-- The bilateral state at spatial coordinate `a` consists of the discounted embedding
of `η` at block zero and that of `w` at block one. -/
def stateCoordinates {m : ℕ} (α : ℝ) (η w : ℕ → Fin m → ℝ)
    (hη : SquareSummable α η) (hw : SquareSummable α w) (a : Fin m) : Fin 2 → TimeSequence :=
  fun b ↦ if b = 0 then complexLp α η hη a else complexLp α w hw a

/-- The discounted bilateral embedding of each block of the real point signal equals
the corresponding bilateral point signal on the embedded state coordinates. -/
theorem complexLp_auxPoint {m : ℕ} (α : ℝ) (η w : ℕ → Fin m → ℝ)
    (hη : SquareSummable α η) (hw : SquareSummable α w) (b : Fin 2) (a : Fin m) :
    complexLp α (auxPoint η w b) (auxPoint_summable hη hw b) a =
      pointSignal α (stateCoordinates α η w hη hw a) b := by
  by_cases hb : b = 0
  · subst b
    change complexLp α (η + (w - zeroDelay w 1))
      (hη.add (hw.sub (hw.zeroDelay 1))) a = _
    rw [complexLp_add α η (w - zeroDelay w 1) hη (hw.sub (hw.zeroDelay 1)) a,
      complexLp_difference α w hw a]
    simp only [pointSignal, stateCoordinates, ite_true, one_ne_zero, ite_false]
  · have hbOne : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    change complexLp α η hη a = complexLp α η hη a
    rfl

/-- The discounted bilateral embedding of each block of the real normal signal equals
the corresponding bilateral normal signal on the embedded state coordinates. -/
theorem complexLp_auxNormal {m : ℕ} (α γ : ℝ) (η w : ℕ → Fin m → ℝ)
    (hη : SquareSummable α η) (hw : SquareSummable α w) (b : Fin 2) (a : Fin m) :
    complexLp α (auxNormal γ η w b) (auxNormal_summable hη hw γ b) a =
      normalSignal α γ (stateCoordinates α η w hη hw a) b := by
  by_cases hb : b = 0
  · subst b
    change complexLp α (-(η - zeroDelay η 1) - auxMultiplier γ w)
      ((hη.sub (hη.zeroDelay 1)).neg.sub (auxMultiplier_summable hw γ)) a = _
    rw [complexLp_sub α (-(η - zeroDelay η 1)) (auxMultiplier γ w)
      (hη.sub (hη.zeroDelay 1)).neg (auxMultiplier_summable hw γ) a,
      complexLp_neg α (η - zeroDelay η 1) (hη.sub (hη.zeroDelay 1)) a,
      complexLp_difference α η hη a, complexLp_auxMultiplier α γ w hw a]
    simp only [normalSignal, stateCoordinates, ite_true, one_ne_zero, ite_false]
  · have hbOne : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    exact complexLp_auxMultiplier α γ w hw a

end

end ADMM.UnitCircle.Initialized
