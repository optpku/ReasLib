/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Regrouping finite product measures -/

public section

open MeasureTheory Function

variable {ι Y α : Type*} [Fintype ι] [Fintype Y] {n : ι → Type*}
  [∀ i, Fintype (n i)] [MeasureSpace α] [SigmaFinite (volume : Measure α)]

namespace MeasureTheory

/-- For a bijection e from the disjoint union of finite sets n_i onto Y, the regrouping map α^Y
→ ∏_i α^(n_i), x ↦ (x(e(i,j)))_{i,j}, preserves the product volume measures. -/
lemma measurePreserving_sigma (e : Sigma n ≃ Y) : MeasurePreserving fun (x : _ → α) i j ↦ x
    (e ⟨i, j⟩) := .comp (.symm (.symm (.piCurry fun _ _ ↦ α)) ⟨by fun_prop, .symm
    (Measure.pi_eq (by simp [MeasurableEquiv.map_apply, ↓Fintype.prod_sigma, ← volume_pi_pi,
  Set.pi, Sigma.forall, Sigma.uncurry]))⟩) (volume_preserving_arrowCongr' e.symm (.refl _) (.id _))

lemma measurePreserving_curry :
    MeasurePreserving (MeasurableEquiv.curry ι Y α) := measurePreserving_sigma (.sigmaEquivProd ..)

lemma measurePreserving_flip : MeasurePreserving (@flip ι Y α) := (measurePreserving_sigma
    (.trans (.sigmaEquivProd ..) (.prodComm ..))).comp measurePreserving_curry.symm

/-- Concatenating two independent finite vectors preserves product volume. -/
theorem measurePreserving_sumElim {κ : Type*} [Fintype κ] :
    MeasurePreserving fun p : (ι → α) × (κ → α) ↦ Sum.elim p.1 p.2 :=
  volume_measurePreserving_sumPiEquivProdPi_symm fun _ ↦ α

omit [Fintype ι] in
@[fun_prop]
theorem measurable_sumElim_pair {κ β : Type*} [MeasurableSpace β] :
    Measurable fun p : (ι → β) × (κ → β) ↦ Sum.elim p.1 p.2 := by
  apply Measurable.of_eval
  rintro (i | j)
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Separate the first two coordinates from an arbitrary finite block. -/
theorem measurePreserving_pair_sumElim :
    MeasurePreserving fun r : α × α × (ι → α) ↦ Sum.elim ![r.1, r.2.1] r.2.2 :=
  (measurePreserving_sumElim.comp ((volume_preserving_finTwoArrow α).symm.prod (.id _))).comp
    volume_preserving_prodAssoc.symm

end MeasureTheory

end
