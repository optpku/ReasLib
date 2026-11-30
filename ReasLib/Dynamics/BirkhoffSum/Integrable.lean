module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Every Birkhoff sum of an integrable observable remains integrable under
an invariant measure. -/
lemma integrable_birkhoffSum (P : Measure Ω) {τ : Ω → Ω} (hτ : MeasurePreserving τ P P)
    {X0 : Ω → ℝ} (hX0 : Integrable X0 P) (n : ℕ) :
    Integrable (fun ω ↦ birkhoffSum τ X0 n ω) P := by
  -- Proof step: unfold the successor recursion `S_{n+1} = X0 + S_n ∘ τ` and use measure
  -- preservation to transport integrability across the shift.
  induction n with
  | zero =>
      simp [birkhoffSum]
  | succ n ih =>
      rw [show (fun ω ↦ birkhoffSum τ X0 (n + 1) ω) =
          fun ω ↦ X0 ω + birkhoffSum τ X0 n (τ ω) by
            funext ω
            exact birkhoffSum_succ_apply' τ X0 n ω]
      exact hX0.add (hτ.integrable_comp_of_integrable ih)

end MeasureTheory
