module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Normed.Group.Bounded
public import ReasLib.Analysis.SpecialFunctions.SquareWave
public import ReasLib.Topology.Periodic

@[expose] public section
section Chap05
section Section01

/-- Definition 5.1.1: Let L > 0. A function f : ℝ → ℂ is periodic with period L
if for every x : ℝ, one has f (x + L) = f x. -/
def IsPeriodicWithPeriod (L : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < L ∧ Function.Periodic f L

/-- Definition 5.1.2 (ℤ-periodic and Lℤ-periodic):
A function `f : ℝ → ℂ` is ℤ-periodic iff it is `1`-periodic, i.e.
`f (x + 1) = f x` for all `x : ℝ`. -/
def IsZPeriodic (f : ℝ → ℂ) : Prop :=
  Function.Periodic f 1

/-- A function is Lℤ-periodic when it is periodic with positive period `L`. -/
abbrev IsLZPeriodic (L : ℝ) (f : ℝ → ℂ) : Prop :=
  IsPeriodicWithPeriod L f

/- Definition 5.1.3 (Integer part and fractional part): for `x : ℝ`, `[x]` is the unique
integer `k : ℤ` such that `k ≤ x < k + 1`. The integer part is `Int.floor x`. -/
#check (Int.floor : ℝ → ℤ)

/- The fractional part of `x : ℝ`, defined by `{x} = x - [x]`, is
`Int.fract x = x - (Int.floor x : ℝ)`. -/
#check (Int.fract : ℝ → ℝ)

/- Helper for Example 5.1.2: if `f` is `L`-periodic, then it is periodic with period `Lk`
for every integer `k`. The canonical theorem uses `(k : ℝ) * L`, which equals
`L * (k : ℝ)` by commutativity of real multiplication. -/
#check (Function.Periodic.int_mul : ∀ {f : ℝ → ℂ} {L : ℝ}, Function.Periodic f L →
  ∀ k : ℤ, Function.Periodic f ((k : ℝ) * L))

/-- Example 5.1.2: sin x, cos x, and exp(ix) are 2π-periodic, hence periodic with period 2πk for
every integer k; the identity function is not periodic with positive period, while the constant
function 1 is L-periodic for every L > 0. -/
theorem periodicity_examples_basic :
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => (Real.sin x : ℂ)) ∧
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => (Real.cos x : ℂ)) ∧
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => Complex.exp (x * Complex.I)) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => (Real.sin x : ℂ)) ((2 * Real.pi) * (k : ℝ))) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => (Real.cos x : ℂ)) ((2 * Real.pi) * (k : ℝ))) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I)) ((2 * Real.pi) * (k : ℝ))) ∧
    (¬ ∃ L : ℝ, IsPeriodicWithPeriod L (fun x : ℝ => (x : ℂ))) ∧
    (∀ L : ℝ, 0 < L → IsPeriodicWithPeriod L (fun _ : ℝ => (1 : ℂ))) := by
  have h2pi : 0 < 2 * Real.pi := by
    positivity
  have hSin2pi := Real.sin_periodic.comp (fun y : ℝ => (y : ℂ))
  have hCos2pi := Real.cos_periodic.comp (fun y : ℝ => (y : ℂ))
  have hExp2pi : Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I))
      (2 * Real.pi) := by
    intro x
    have hExp := Complex.exp_mul_I_periodic (x : ℂ)
    simpa using hExp
  refine ⟨?_, ?_⟩
  · exact ⟨h2pi, hSin2pi⟩
  · refine ⟨?_, ?_⟩
    · exact ⟨h2pi, hCos2pi⟩
    · refine ⟨?_, ?_⟩
      · exact ⟨h2pi, hExp2pi⟩
      · refine ⟨?_, ?_⟩
        · intro k
          simpa [mul_comm] using hSin2pi.int_mul k
        · refine ⟨?_, ?_⟩
          · intro k
            simpa [mul_comm] using hCos2pi.int_mul k
          · refine ⟨?_, ?_⟩
            · intro k
              simpa [mul_comm] using hExp2pi.int_mul k
            · refine ⟨?_, ?_⟩
              · intro h
                rcases h with ⟨L, hLpos, hper⟩
                have hNotInj : ¬ Function.Injective (fun x : ℝ => (x : ℂ)) :=
                  Function.Periodic.not_injective hper (ne_of_gt hLpos)
                exact hNotInj Complex.ofReal_injective
              · intro L hL
                refine ⟨hL, ?_⟩
                intro x
                rfl

/-- Corollary 5.1.1 (kL-shift invariance): If f : ℝ → ℂ is L-periodic, then
f (x + kL) = f x for all x : ℝ and k : ℤ. In particular, if f is 1-periodic,
then f (x + k) = f x for all k : ℤ. -/
theorem periodic_integer_shift_invariance :
    (∀ {L : ℝ} {f : ℝ → ℂ}, IsPeriodicWithPeriod L f →
      ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x) ∧
    (∀ {f : ℝ → ℂ}, IsPeriodicWithPeriod 1 f →
      ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ)) = f x) := by
  refine ⟨?_, ?_⟩
  · intro L f hIsPer x k
    exact hIsPer.2.int_mul k x
  · intro f hIsPer1 x k
    simpa only [mul_one] using hIsPer1.2.int_mul k x

/- The square-wave function on `ℝ`, defined by its fractional part: value `1` on the first
half of each unit interval and `0` on the second half. Explicitly, its value is
`if Int.fract x < (1 / 2 : ℝ) then (1 : ℂ) else 0`. -/
#check (Complex.squareWave : ℝ → ℂ)

/-- Example 5.1.4: For `n : ℤ`, the functions `x ↦ cos(2πnx)`, `x ↦ sin(2πnx)`, and
`x ↦ exp(2πinx)` are all `ℤ`-periodic (equivalently `1`-periodic). Another `ℤ`-periodic
function is the square wave. -/
theorem zPeriodic_trig_modes_and_squareWave (n : ℤ) :
    IsZPeriodic (fun x : ℝ => (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ)) ∧
    IsZPeriodic (fun x : ℝ => (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ)) ∧
    IsZPeriodic (fun x : ℝ => Complex.exp (2 * Real.pi * (n : ℝ) * x * Complex.I)) ∧
    IsZPeriodic Complex.squareWave := by
  have hSinBase := Real.sin_periodic.comp (fun y : ℝ => (y : ℂ))
  have hCosBase := Real.cos_periodic.comp (fun y : ℝ => (y : ℂ))
  have hExpBase : Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I))
      (2 * Real.pi) := by
    intro x
    have hExp := Complex.exp_mul_I_periodic (x : ℂ)
    simpa using hExp
  have hCosIntMul :
      Function.Periodic (fun t : ℝ => (Real.cos t : ℂ)) ((n : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using hCosBase.int_mul n
  have hSinIntMul :
      Function.Periodic (fun t : ℝ => (Real.sin t : ℂ)) ((n : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using hSinBase.int_mul n
  have hExpIntMul :
      Function.Periodic (fun t : ℝ => Complex.exp (t * Complex.I)) ((n : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using hExpBase.int_mul n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hArg :
        2 * Real.pi * (n : ℝ) * (x + 1) =
          (2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi)) := by
      ring
    calc
      (Real.cos (2 * Real.pi * (n : ℝ) * (x + 1)) : ℂ)
          = (Real.cos ((2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi))) : ℂ) := by
              rw [hArg]
      _ = (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ) := by
            exact hCosIntMul (2 * Real.pi * (n : ℝ) * x)
  · intro x
    have hArg :
        2 * Real.pi * (n : ℝ) * (x + 1) =
          (2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi)) := by
      ring
    calc
      (Real.sin (2 * Real.pi * (n : ℝ) * (x + 1)) : ℂ)
          = (Real.sin ((2 * Real.pi * (n : ℝ) * x) + ((n : ℝ) * (2 * Real.pi))) : ℂ) := by
              rw [hArg]
      _ = (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ) := by
            exact hSinIntMul (2 * Real.pi * (n : ℝ) * x)
  · intro x
    simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using
      (hExpIntMul (2 * Real.pi * (n : ℝ) * x))
  · exact Complex.squareWave_periodic

/-- Lemma 5.1.5a (Basic properties of `C(ℝ/ℤ;ℂ)` (a), Boundedness): if
`f : ℝ → ℂ` is continuous and `ℤ`-periodic, then `f` is bounded. -/
lemma isZPeriodic_continuous_bounded
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : IsZPeriodic f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  have hbounded : Bornology.IsBounded (Set.range f) :=
    Function.Periodic.isBounded_of_continuous hf_per one_ne_zero hf_cont
  rcases hbounded.exists_norm_le with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  exact hC (f x) hx

/-- Lemma 5.1.5b (Basic properties of `C(ℝ/ℤ;ℂ)` (b), vector space and algebra properties):
if `f, g : ℝ → ℂ` are continuous and `ℤ`-periodic, then `f + g`, `f - g`, and `f * g`
are continuous and `ℤ`-periodic; and for any scalar `c : ℂ`, `c • f` is continuous and
`ℤ`-periodic. -/
lemma isZPeriodic_continuous_add_sub_mul_smul
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g)
    (c : ℂ) :
    (Continuous (f + g) ∧ IsZPeriodic (f + g)) ∧
    (Continuous (f - g) ∧ IsZPeriodic (f - g)) ∧
    (Continuous (f * g) ∧ IsZPeriodic (f * g)) ∧
    (Continuous (c • f) ∧ IsZPeriodic (c • f)) := by
  exact ⟨⟨hf.1.add hg.1, hf.2.add hg.2⟩,
    ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩,
    ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩,
    ⟨hf.1.const_smul c, hf.2.smul c⟩⟩

/-- Lemma 5.1.5c (Basic properties of C(ℝ/ℤ;ℂ) (c), closure under uniform limits):
if (fₙ) is a sequence of continuous ℤ-periodic functions converging uniformly to f,
then f is continuous and ℤ-periodic. -/
lemma isZPeriodic_continuous_of_tendstoUniformly
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hcont : ∀ n : ℕ, Continuous (u n))
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (hlim : TendstoUniformly u f Filter.atTop) :
    Continuous f ∧ IsZPeriodic f := by
  have hContF : Continuous f :=
    hlim.continuous (Filter.Frequently.of_forall hcont)
  have hPerF : IsZPeriodic f :=
    Function.periodic_of_tendsto (Filter.Eventually.of_forall hper) hlim.tendsto_at
  exact ⟨hContF, hPerF⟩

end Section01
end Chap05
end
