/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import ReasLib.MeasureTheory.Measure.Stieltjes

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite products of measures

The product of finitely many σ-finite measures is characterized among σ-finite
measures by its values on measurable rectangles. For finite or Lebesgue–Stieltjes
measures on `ℝ`, half-open rectangles suffice.

The module also identifies the Lebesgue density of a product of finite measures
with densities as the product of the coordinate densities. Splitting off the last
two coordinates gives their marginals and the product measure on the prefix.
-/

public section

open Set
open scoped BigOperators

namespace MeasureTheory.Measure

universe u

/-- For a finite dependent family of measurable spaces with σ-finite measures, there is a
unique σ-finite measure on the product measurable space whose mass on each measurable
rectangle is the product of the factor masses. -/
theorem existsUnique_sigmaFinite_pi
    {n : ℕ} {Ω : Fin n → Type u} [∀ i, MeasurableSpace (Ω i)]
    (μs : ∀ i, Measure (Ω i)) (hμs : ∀ i, SigmaFinite (μs i)) :
    ∃! μ : Measure ((i : Fin n) → Ω i),
      SigmaFinite μ ∧
        ∀ s : ∀ i, Set (Ω i), (∀ i, MeasurableSet (s i)) →
          μ (univ.pi s) = ∏ i, μs i (s i) := by
  refine ⟨Measure.pi μs, ⟨@Measure.pi.sigmaFinite _ _ _ _ μs hμs, ?_⟩, ?_⟩
  · intro s _
    exact @Measure.pi_pi _ _ _ _ μs hμs s
  · intro ν hν
    exact (@Measure.pi_eq _ _ _ _ μs hμs ν hν.2).symm

/-- Agreement with the product of the side masses on all half-open coordinate rectangles
determines the finite product measure when each factor is spanned by half-open intervals
of finite mass. -/
theorem pi_eq_of_Ioc
    {n : ℕ} (μs : Fin n → Measure ℝ)
    (hspan :
      ∀ i, (μs i).FiniteSpanningSetsIn {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S})
    {ν : Measure (Fin n → ℝ)}
    (hν : ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
      ν (univ.pi fun i ↦ Ioc (a i) (b i)) = ∏ i, μs i (Ioc (a i) (b i))) :
    Measure.pi μs = ν := by
  refine Measure.pi_eq_generateFrom (μ := μs)
    (C := fun _ ↦ {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S})
    (fun _ ↦ (borel_eq_generateFrom_Ioc ℝ).symm)
    (fun _ ↦ isPiSystem_Ioc (α := ℝ) id id) hspan ?_
  intro s hs
  change ∀ i, ∃ l u : ℝ, l < u ∧ Ioc l u = s i at hs
  choose a b hab hEq using hs
  have hSides : (fun i ↦ Ioc (a i) (b i)) = s := funext hEq
  rw [← hSides]
  exact hν a b hab

/-- For a finite family of real Borel measures, each finite or Lebesgue–Stieltjes,
there is a unique σ-finite measure on `Fin n → ℝ` whose mass on every half-open rectangle
with strictly ordered endpoints is the product of the one-dimensional interval masses. -/
theorem existsUnique_sigmaFinite_pi_of_finite_or_stieltjes
    (n : ℕ) (μs : Fin n → Measure ℝ) (hμs : ∀ i, IsFiniteOrStieltjes (μs i)) :
    ∃! μ : Measure (Fin n → ℝ),
      SigmaFinite μ ∧
        ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
          μ (univ.pi fun i ↦ Ioc (a i) (b i)) = ∏ i, μs i (Ioc (a i) (b i)) := by
  have hspan :
      ∀ i, (μs i).FiniteSpanningSetsIn {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} :=
    fun i ↦ (hμs i).finiteSpanningSetsIn_Ioc
  refine ⟨Measure.pi μs, ⟨(Measure.FiniteSpanningSetsIn.pi hspan).sigmaFinite, ?_⟩, ?_⟩
  · intro a b _
    exact @Measure.pi_pi _ _ _ _ μs (fun i ↦ (hμs i).sigmaFinite) (fun i ↦ Ioc (a i) (b i))
  · intro ν hν
    exact (pi_eq_of_Ioc μs hspan hν.2).symm

/-- On `Fin n`, the product of one-dimensional `withDensity` measures is
the `withDensity` measure of the coordinatewise product density. -/
lemma pi_fin_withDensity {n : ℕ}
    (g : Fin n → ℝ → ENNReal) (hg : ∀ i, Measurable (g i))
    [∀ i, IsFiniteMeasure (volume.withDensity (g i))] :
    Measure.pi (fun i ↦ volume.withDensity (g i)) =
      volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i, g i (x i)) := by
  induction n with
  | zero =>
      -- Proof comment: in dimension `0`, both measures are the unit mass on the unique point.
      calc
        Measure.pi (fun i : Fin 0 ↦ volume.withDensity (g i))
            = Measure.dirac (fun i ↦ i.elim0) := by
                simpa using
                  (Measure.pi_of_empty
                    (μ := fun i : Fin 0 ↦ volume.withDensity (g i))
                    (x := fun i ↦ i.elim0))
        _ = (volume : Measure (Fin 0 → ℝ)) := by
              simpa using
                (Measure.volume_pi_eq_dirac
                  (α := fun _ : Fin 0 ↦ ℝ) (x := fun i ↦ i.elim0)).symm
        _ = volume.withDensity (fun x : Fin 0 → ℝ ↦ ∏ i : Fin 0, g i (x i)) := by
              simp
  | succ n ihn =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have htail_meas :
          Measurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i.succ (x i)) := by
        exact Finset.measurable_prod Finset.univ fun i _ ↦
          (hg i.succ).comp (continuous_apply i).measurable
      have hprod_meas :
          Measurable (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), g i (x i)) := by
        exact Finset.measurable_prod Finset.univ fun i _ ↦
          (hg i).comp (continuous_apply i).measurable

      apply (MeasurableEmbedding.map_injective e.measurableEmbedding)
      calc
        Measure.map e (Measure.pi (fun i : Fin (n + 1) ↦ volume.withDensity (g i)))
            = (volume.withDensity (g 0)).prod
                (Measure.pi (fun i : Fin n ↦ volume.withDensity (g i.succ))) := by
              simpa [e] using
                (measurePreserving_piFinSuccAbove
                  (fun i : Fin (n + 1) ↦ volume.withDensity (g i)) 0).map_eq
        _ = (volume.withDensity (g 0)).prod
              (volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i.succ (x i))) := by
              rw [ihn (g := fun i : Fin n ↦ g i.succ) (hg := fun i ↦ hg i.succ)]
        _ = ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
              (fun z : ℝ × (Fin n → ℝ) ↦ g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i)) := by
              rw [prod_withDensity (hg 0) htail_meas]
        _ = Measure.map e
              (volume.withDensity (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), g i (x i))) := by
              symm
              simpa [e, Measure.volume_eq_prod, hprod_meas, htail_meas, MeasurableEquiv.piFinSuccAbove_symm_apply,
                Fin.insertNthEquiv, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove,
                cast_eq, Fin.cons_zero, Fin.cons_succ] using
                map_withDensity_of_volumePreserving
                  (e := e)
                  (hpres := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
                  (g := fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), g i (x i))
                  hprod_meas

end MeasureTheory.Measure

namespace MeasurableEquiv

/-- Splitting off the last coordinate from a finite tuple leaves
the `Fin.castSucc` prefix in the second component. -/
lemma piFinSuccAbove_last_snd {α : Type*} [MeasurableSpace α] {n : ℕ} :
    Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) (Fin.last n) =
      fun z : Fin (n + 1) → α ↦ fun i : Fin n ↦ z i.castSucc := by
  funext z i
  -- Proof comment: for `Fin.last`, `succAbove` is exactly `Fin.castSucc`, so the tail component is
  -- the usual prefix of the finite tuple.
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]

end MeasurableEquiv

namespace MeasureTheory.Measure

/-- Splitting the last two coordinates off a finite product law
gives the terminal marginal, the penultimate marginal, and the `Fin.castSucc.castSucc` prefix
product law. -/
lemma pi_map_lastTwoPrefix
    {α : Type*} [MeasurableSpace α] {k : ℕ} (μ : Fin (k + 2) → Measure α) [∀ i : Fin (k + 2), SigmaFinite (μ i)] :
    Measure.map
      (fun z : Fin (k + 2) → α ↦
        (z (Fin.last (k + 1)),
          (z (Fin.castSucc (Fin.last k)), fun i : Fin k ↦ z i.castSucc.castSucc)))
      (Measure.pi μ) =
        (μ (Fin.last (k + 1))).prod
          ((μ (Fin.castSucc (Fin.last k))).prod
            (Measure.pi fun i : Fin k ↦ μ i.castSucc.castSucc)) := by
  let eLast : (Fin (k + 2) → α) ≃ᵐ α × (Fin (k + 1) → α) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ α) (Fin.last (k + 1))
  let eHead : (Fin (k + 1) → α) ≃ᵐ α × (Fin k → α) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) (Fin.last k)
  let μPrefix : Fin (k + 1) → Measure α := fun i ↦ μ i.castSucc
  have hsplit :
      (fun z : Fin (k + 2) → α ↦
        (z (Fin.last (k + 1)),
          (z (Fin.castSucc (Fin.last k)), fun i : Fin k ↦ z i.castSucc.castSucc))) =
        (fun q : α × (Fin (k + 1) → α) ↦ (q.1, eHead q.2)) ∘ eLast := by
    funext z
    apply Prod.ext
    · simp [eLast, MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]
    · apply Prod.ext
      · simp [eLast, eHead, MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]
      · ext i
        simp [eLast, eHead, MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]
  have hLast :
      Measure.map eLast (Measure.pi μ) =
        (μ (Fin.last (k + 1))).prod (Measure.pi μPrefix) := by
    -- Proof comment: the first split isolates the terminal coordinate and leaves the cast-succ
    -- prefix under the finite product law.
    simpa [eLast, μPrefix, Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove μ (Fin.last (k + 1))).map_eq
  have hHead :
      Measure.map eHead (Measure.pi μPrefix) =
        (μ (Fin.castSucc (Fin.last k))).prod
          (Measure.pi fun i : Fin k ↦ μ i.castSucc.castSucc) := by
    -- Proof comment: the second split repeats the same `Fin.last` factorization on the remaining
    -- prefix product law.
    simpa [eHead, μPrefix, Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove μPrefix (Fin.last k)).map_eq
  calc
    Measure.map
        (fun z : Fin (k + 2) → α ↦
          (z (Fin.last (k + 1)),
          (z (Fin.castSucc (Fin.last k)), fun i : Fin k ↦ z i.castSucc.castSucc)))
        (Measure.pi μ)
        =
      Measure.map (fun q : α × (Fin (k + 1) → α) ↦ (q.1, eHead q.2))
        (Measure.map eLast (Measure.pi μ)) := by
          rw [hsplit, Measure.map_map
            (show Measurable (fun q : α × (Fin (k + 1) → α) ↦ (q.1, eHead q.2)) by
              exact measurable_fst.prodMk (eHead.measurable.comp measurable_snd))
            eLast.measurable]
    _ = Measure.map (fun q : α × (Fin (k + 1) → α) ↦ (q.1, eHead q.2))
          ((μ (Fin.last (k + 1))).prod (Measure.pi μPrefix)) := by
            rw [hLast]
    _ = (μ (Fin.last (k + 1))).prod (Measure.map eHead (Measure.pi μPrefix)) := by
          have hmap :=
            (Measure.map_prod_map
              (μa := μ (Fin.last (k + 1)))
              (μc := Measure.pi μPrefix)
              (f := fun x : α ↦ x)
              (g := eHead)
              measurable_id eHead.measurable).symm
          rw [Measure.map_id'] at hmap
          exact hmap
    _ = (μ (Fin.last (k + 1))).prod
          ((μ (Fin.castSucc (Fin.last k))).prod
            (Measure.pi fun i : Fin k ↦ μ i.castSucc.castSucc)) := by
          rw [hHead]

end MeasureTheory.Measure
