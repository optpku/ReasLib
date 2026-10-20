module
public import ReasLib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory

section Chap08
section Section05

/-- Helper for Theorem 8.6: absolute integrability of a real-valued function on `ℝ²`
implies its integrability. -/
lemma helperForTheorem_8_6_integrable_of_absIntegrable
    (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)) :
    Integrable f := by
  have hnorm : Integrable (fun z : ℝ × ℝ => ‖f z‖) := by
    simpa [Real.norm_eq_abs] using hfin
  exact (integrable_norm_iff hf_meas.aestronglyMeasurable).1 hnorm

/- Helper for Theorem 8.6: integrability on `ℝ²` gives a.e. integrable sections
and integrability of the iterated-integral functions. -/
#check (MeasureTheory.integrable_sections_and_iterated_integrals_R2 :
    ∀ (f : ℝ × ℝ → ℝ)
    (hf_int : Integrable f),
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)))

/- Helper for Theorem 8.6: Fubini equalities for an integrable real-valued function on `ℝ²`. -/
#check (MeasureTheory.fubini_equalities_R2 :
    ∀ (f : ℝ × ℝ → ℝ)
    (hf_int : Integrable f),
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)))

/- Helper for Theorem 8.6: Tonelli equalities for the absolute value `|f|` on `ℝ²`. -/
#check (MeasureTheory.integral_abs_iterated_equalities_R2 :
    ∀ (f : ℝ × ℝ → ℝ)
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)),
    (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)))

/- Theorem 8.6 (Fubini--Tonelli for absolutely integrable functions on `ℝ²`):
if `f : ℝ × ℝ → ℝ` is Lebesgue measurable and `∫ |f| < ∞` on `ℝ²`, then for almost every
`x` the section `y ↦ f (x, y)` is integrable, for almost every `y` the section `x ↦ f (x, y)`
is integrable, the iterated-integral functions are integrable, and both the Fubini equalities
for `f` and for `|f|` hold. -/
#check (MeasureTheory.fubini_tonelli_absolutely_integrable_R2 :
    ∀ (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)),
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, |f z| ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, |f (x, y)| ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)))

/- Theorem 8.7 (Fubini's theorem): if `f : ℝ × ℝ → ℝ` is Lebesgue measurable and
`∫ |f| < ∞` on `ℝ²`, then (1) for almost every `x`, the section `y ↦ f (x, y)` is
absolutely integrable and `F x := ∫ y, f (x, y)` defines an `L¹` function of `x`;
(2) for almost every `y`, the section `x ↦ f (x, y)` is absolutely integrable and
`G y := ∫ x, f (x, y)` defines an `L¹` function of `y`; and (3) the two iterated
integrals agree with the integral over `ℝ²`. -/
#check (MeasureTheory.fubini_theorem_R2 :
    ∀ (f : ℝ × ℝ → ℝ)
    (hf_meas : AEMeasurable f (volume : Measure (ℝ × ℝ)))
    (hfin : Integrable (fun z : ℝ × ℝ => |f z|)),
    (∀ᵐ x : ℝ ∂(volume : Measure ℝ), Integrable (fun y : ℝ => f (x, y))) ∧
    Integrable (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∀ᵐ y : ℝ ∂(volume : Measure ℝ), Integrable (fun x : ℝ => f (x, y))) ∧
    Integrable (fun y : ℝ => ∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∧
    (∫ x : ℝ, (∫ y : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) =
      (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) ∧
    (∫ z : ℝ × ℝ, f z ∂(volume : Measure (ℝ × ℝ))) =
      (∫ y : ℝ, (∫ x : ℝ, f (x, y) ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)))

end Section05
end Chap08
