/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Algebra.Field.Periodic

/-!
# Periodic derivatives on rectangular boxes

The fluxes through opposite faces cancel if each component of the field
is periodic along the corresponding edge. Applying this to a field with
one nonzero component shows that a periodic directional derivative has
zero integral. The target may be any real Banach space.
-/

public section

open Set

/-- A function invariant under a rectangular lattice has every coordinate period. -/
theorem Function.Periodic.of_lattice {ι E : Type*} [DecidableEq ι]
    {f : (ι → ℝ) → E} {l : ι → ℝ}
    (hf : ∀ x (k : ι → ℤ), f (x + fun i => l i * k i) = f x) (j : ι) :
    Function.Periodic f (Pi.single j (l j)) := by
  intro x
  have e : Pi.single j (l j) = fun i => l i * ((Pi.single j 1 : ι → ℤ) i : ℝ) := by
    ext i
    by_cases h : i = j <;> simp [h]
  rw [e, hf]

namespace MeasureTheory

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : Fin (n + 1) → ℝ}

/-- Periodicity of the normal components suffices to cancel all boundary fluxes. -/
theorem integral_divergence_eq_zero_of_periodic (hle : a ≤ b)
    (F : Fin (n + 1) → (Fin (n + 1) → ℝ) → E)
    (F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] E)
    (hd : ∀ x j, HasFDerivAt (F j) (F' j x) x)
    (hi : IntegrableOn (fun x => ∑ j, F' j x (Pi.single j 1)) (Icc a b))
    (hp : ∀ j, Function.Periodic (F j) (Pi.single j (b j - a j))) :
    (∫ x in Icc a b, ∑ j, F' j x (Pi.single j 1)) = 0 := by
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hle F F' ∅ countable_empty
    (fun j x _ => (hd x j).continuousAt.continuousWithinAt) (fun x _ j => hd x j) hi]
  apply Finset.sum_eq_zero
  intro j _
  have hh (x : Fin n → ℝ) : F j (j.insertNth (b j) x) = F j (j.insertNth (a j) x) := by
    have he : j.insertNth (b j) x = j.insertNth (a j) x + (Pi.single j (b j - a j) : Fin (n + 1) → ℝ) := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
      · simp
      · simp [Fin.succAbove_ne]
    rw [he, hp j]
  simp only [hh, sub_self]

/-- A period in a single coordinate suffices for the integral of the corresponding
partial derivative to vanish. -/
theorem integral_fderiv_single_eq_zero_of_periodic (hle : a ≤ b)
    {g : (Fin (n + 1) → ℝ) → E} (hg : ContDiff ℝ 1 g) (j : Fin (n + 1))
    (hp : Function.Periodic g (Pi.single j (b j - a j))) :
    (∫ x in Icc a b, fderiv ℝ g x (Pi.single j 1)) = 0 := by
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → E := fun k => if k = j then g else fun _ => 0
  let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] E :=
    fun k x => if k = j then fderiv ℝ g x else 0
  have he (x : Fin (n + 1) → ℝ) :
      (∑ k, F' k x (Pi.single k 1)) = fderiv ℝ g x (Pi.single j 1) := by
    simp [F', apply_ite, ite_apply]
  have hd : ∀ x k, HasFDerivAt (F k) (F' k x) x := by
    intro x k
    by_cases hk : k = j <;> simp only [F, F', hk, ite_true, ite_false]
    · exact (hg.differentiable one_ne_zero x).hasFDerivAt
    · exact hasFDerivAt_const _ _
  have hi : IntegrableOn (fun x => ∑ k, F' k x (Pi.single k 1)) (Icc a b) := by
    simp_rw [he]
    exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrableOn_Icc
  simp_rw [← he]
  apply integral_divergence_eq_zero_of_periodic hle F F' hd hi
  intro k
  by_cases hk : k = j
  · simpa only [F, hk, ite_true] using hp
  · intro x
    simp [F, hk]

end MeasureTheory
