module

public import ReasLib.Geometry.Convex.Cone.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

open scoped BigOperators

namespace ConvexCone

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The signed generators lift `A` with balance coordinate `1` and the negatives
of points of `B` with balance coordinate `-1`, then apply `e`. -/
def signedGenerators (e : (V × ℝ) ≃ₗ[ℝ] W) (A B : Set V) : Set W :=
  {w | (∃ p ∈ A, w = e (p, 1)) ∨ ∃ q ∈ B, w = e (-q, -1)}

/-- Membership in the signed generators is given by the upper and lower lift branches. -/
theorem mem_signedGenerators {e : (V × ℝ) ≃ₗ[ℝ] W} {A B : Set V} {w : W} :
    w ∈ signedGenerators e A B ↔
      (∃ p ∈ A, w = e (p, 1)) ∨ ∃ q ∈ B, w = e (-q, -1) :=
  Iff.rfl

/-- A raw cone point of zero balance splits into upper and lower finite combinations
on a common index set, with nonnegative weights and equal total mass. -/
theorem split_signedHull_zero {e : (V × ℝ) ≃ₗ[ℝ] W} {A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) {z : V}
    (hz : e (z, 0) ∈ hull ℝ (signedGenerators e A B)) :
    ∃ m : ℕ, ∃ p q : Fin m → V, ∃ lam mu : Fin m → ℝ,
      (∀ i, p i ∈ A) ∧ (∀ i, q i ∈ B) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ mu i) ∧
      z = (∑ i, lam i • p i) - (∑ i, mu i • q i) ∧
      ∑ i, lam i = ∑ i, mu i := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨m, v, c, hv, hc, hsum⟩ := exists_fin_sum_of_mem_hull hz
  -- Use arbitrary points on the inactive branches, where the weights are zero.
  have hsplit (i : Fin m) :
      ∃ p ∈ A, ∃ q ∈ B, ∃ l t : ℝ, 0 ≤ l ∧ 0 ≤ t ∧
        c i • v i = e (l • (p, (1 : ℝ)) - t • (q, (1 : ℝ))) := by
    rcases mem_signedGenerators.mp (hv i) with ⟨p, hp, h⟩ | ⟨q, hq, h⟩
    · exact ⟨p, hp, b, hb, c i, 0, hc i, le_rfl, by rw [h]; simp only [zero_smul, sub_zero, map_smul]⟩
    · refine ⟨a, ha, q, hq, 0, c i, le_rfl, hc i, ?_⟩
      rw [h]
      change c i • e (-(q, (1 : ℝ))) = _
      simp only [zero_smul, zero_sub, ← map_smul, smul_neg]
  choose p hp q hq lam mu hlam hmu hterm using hsplit
  have heq : (z, (0 : ℝ)) =
      (∑ i, lam i • (p i, (1 : ℝ))) - (∑ i, mu i • (q i, (1 : ℝ))) := by
    apply e.injective
    simpa only [hterm, ← map_sum, Finset.sum_sub_distrib, map_sub] using hsum
  refine ⟨m, p, q, lam, mu, hp, hq, hlam, hmu, ?_, ?_⟩
  · simpa [Prod.fst_sum] using congrArg Prod.fst heq
  · exact sub_eq_zero.mp (by simpa [Prod.snd_sum, smul_eq_mul] using (congrArg Prod.snd heq).symm)

/-- A positive lift and a negative lift give a raw cone point at balance zero,
whose vector component is the difference of the two points. -/
theorem mem_signedHull_of_commonPoint {e : (V × ℝ) ≃ₗ[ℝ] W} {A B : Set V} {p q : V}
    (hp : p ∈ A) (hq : q ∈ B) :
    e (p - q, 0) ∈ hull ℝ (signedGenerators e A B) := by
  have hp' : e (p, 1) ∈ hull ℝ (signedGenerators e A B) :=
    subset_hull (mem_signedGenerators.mpr (Or.inl ⟨p, hp, rfl⟩))
  have hq' : e (-q, -1) ∈ hull ℝ (signedGenerators e A B) :=
    subset_hull (mem_signedGenerators.mpr (Or.inr ⟨q, hq, rfl⟩))
  have hadd : (p, (1 : ℝ)) + (-q, (-1 : ℝ)) = (p - q, 0) := by
    ext <;> simp [sub_eq_add_neg]
  rw [← hadd, map_add]
  exact (hull ℝ (signedGenerators e A B)).add_mem hp' hq'

/-- A zero-balance point of the raw signed cone of two nonempty convex sets
is a nonnegative common mass times a difference of points of the sets. -/
theorem exists_smul_sub_of_mem_signedHull_zero {e : (V × ℝ) ≃ₗ[ℝ] W} {A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAc : Convex ℝ A) (hBc : Convex ℝ B) {z : V}
    (hz : e (z, 0) ∈ hull ℝ (signedGenerators e A B)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∃ p ∈ A, ∃ q ∈ B, z = τ • (p - q) := by
  obtain ⟨m, p, q, lam, mu, hp, hq, hlam, hmu, hvec, hmass⟩ :=
    split_signedHull_zero hA hB hz
  let τ : ℝ := ∑ i, lam i
  have hτ : 0 ≤ τ := Finset.sum_nonneg fun i _ ↦ hlam i
  have hmuτ : ∑ i, mu i = τ := hmass.symm
  refine ⟨τ, hτ, ?_⟩
  by_cases hzero : τ = 0
  · -- Nonnegative coefficients all vanish at zero total mass.
    have hzeroL (i : Fin m) : lam i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hlam i)).mp hzero i (Finset.mem_univ i)
    have hzeroM (i : Fin m) : mu i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hmu i)).mp
        (hmuτ.trans hzero) i (Finset.mem_univ i)
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨a, ha, b, hb, by simpa [hzero, hzeroL, hzeroM] using hvec⟩
  · -- Positive mass permits normalization to barycenters in the two convex sets.
    have hpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hzero)
    let a := Finset.univ.centerMass lam p
    let b := Finset.univ.centerMass mu q
    refine ⟨a, hAc.centerMass_mem (fun i _ ↦ hlam i) hpos (fun i _ ↦ hp i),
      b, hBc.centerMass_mem (fun i _ ↦ hmu i) (hmuτ.symm ▸ hpos) (fun i _ ↦ hq i), ?_⟩
    have hlamτ : ∑ i, lam i = τ := rfl
    simpa only [a, b, Finset.centerMass, hlamτ, hmuτ, smul_sub, smul_smul,
      mul_inv_cancel₀ hzero, one_smul] using hvec

/-- If the upper heights dominate the lower heights on each common base fiber,
every pure vertical point in the raw signed cone at zero balance has nonnegative height. -/
theorem vertical_nonneg_of_mem_signedHull {e : ((V × ℝ) × ℝ) ≃ₗ[ℝ] W}
    {A B : Set (V × ℝ)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : Convex ℝ A) (hBc : Convex ℝ B)
    (horder : ∀ p ∈ A, ∀ q ∈ B, p.1 = q.1 → q.2 ≤ p.2)
    {δ : ℝ} (hδ : e ((0, δ), 0) ∈ hull ℝ (signedGenerators e A B)) : 0 ≤ δ := by
  obtain ⟨τ, hτ, p, hp, q, hq, hvec⟩ :=
    exists_smul_sub_of_mem_signedHull_zero hA hB hAc hBc hδ
  have hheight : δ = τ * (p.2 - q.2) := congrArg Prod.snd hvec
  by_cases hzero : τ = 0
  · simp [hheight, hzero]
  · have hbase : τ • (p.1 - q.1) = 0 := (congrArg Prod.fst hvec).symm
    have heq : p.1 = q.1 := sub_eq_zero.mp ((smul_eq_zero.mp hbase).resolve_left hzero)
    rw [hheight]
    exact mul_nonneg hτ (sub_nonneg.mpr (horder p hp q hq heq))

end ConvexCone
