/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Radial
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Proximal mappings of signed norm penalties

For `λ > 0`, the proximal mapping of `λ ‖·‖` in a real inner product
space is radial shrinkage. It sends the closed ball of radius `λ` to zero
and reduces the norm of every point outside that ball by `λ`. The negative
penalty `-λ ‖·‖` increases the norm of each nonzero point by `λ` along its
ray and has the whole sphere of radius `λ` as its proximal set at zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

universe u

noncomputable section

open Function

variable {E : Type u} [NormedAddCommGroup E]

/-- The norm penalty `x ↦ λ ‖x‖`. -/
def norm_penalty (lam : ℝ) : E → EReal :=
  fun x ↦ ((lam * ‖x‖ : ℝ) : EReal)

/-- Evaluating `norm_penalty λ` at `x` gives the value `λ ‖x‖`. -/
@[simp] theorem norm_penalty_apply (lam : ℝ) (x : E) :
    norm_penalty lam x = ((lam * ‖x‖ : ℝ) : EReal) :=
  rfl

/-- The norm penalty is the radial lift of the scalar nonnegative-ray linear penalty. -/
theorem norm_penalty_eq_nonnegative_linear_penalty_comp_norm (lam : ℝ) :
    norm_penalty lam = nonnegative_linear_penalty lam ∘ (norm : E → ℝ) := by
  funext x
  simp [norm_penalty, nonnegative_linear_penalty, extendedIndicator]

section

variable [InnerProductSpace ℝ E]

private theorem lowerSemicontinuous_nonnegative_linear_penalty (lam : ℝ) :
    LowerSemicontinuous (nonnegative_linear_penalty lam) := by
  rw [lowerSemicontinuous_iff_isClosed_real_epigraph]
  have hepigraph :
      realEpigraph (nonnegative_linear_penalty lam) =
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 ≤ p.2} := by
    ext p
    change nonnegative_linear_penalty lam p.1 ≤ (p.2 : EReal) ↔ 0 ≤ p.1 ∧ lam * p.1 ≤ p.2
    by_cases hp : 0 ≤ p.1
    · rw [nonnegative_linear_penalty_apply, ite_eq_left hp]
      rw [EReal.coe_mul]
      constructor
      · intro h
        exact ⟨hp, EReal.coe_le_coe_iff.mp h⟩
      · intro h
        exact EReal.coe_le_coe_iff.mpr h.2
    · simp [nonnegative_linear_penalty_apply, hp]
  rw [hepigraph]
  have hnonneg : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  have hlinear : IsClosed {p : ℝ × ℝ | lam * p.1 ≤ p.2} :=
    isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  simpa [Set.ofPred_and] using hnonneg.inter hlinear

private theorem isConvexFunction_extendedIndicator_Ici :
    is_convex_function (extendedIndicator (Set.Ici (0 : ℝ))) := by
  have hconv : Convex ℝ (realEpigraph (δ_ (Set.Ici (0 : ℝ)))) := by
    change Convex ℝ {p : ℝ × ℝ | (δ_ (Set.Ici (0 : ℝ))) p.1 ≤ (p.2 : EReal)}
    rw [extendedIndicator_real_epigraph_set_eq]
    simpa using (convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ))
  simpa [is_convex_function, realEpigraph] using hconv

private theorem isConvex_nonnegative_linear_penalty (lam : ℝ) :
    is_convex_function (nonnegative_linear_penalty lam) := by
  have hind : is_convex_function (extendedIndicator (Set.Ici (0 : ℝ))) :=
    isConvexFunction_extendedIndicator_Ici
  have hlin : is_convex_function ((fun t : ℝ ↦ lam * t).toEReal) := by
    exact toEReal_isConvexFunction <| by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      change lam * (a * x + b * y) ≤ a * (lam * x) + b * (lam * y)
      nlinarith [hab]
  simpa [nonnegative_linear_penalty, Function.toEReal, Pi.add_apply] using
    is_convex_function_pointwise_add hind hlin
      (by
        intro t
        by_cases ht : 0 ≤ t
        · simp [extendedIndicator, ht]
        · have ht' : t ∈ Set.Iio (0 : ℝ) := by
            simpa using ht
          simp [extendedIndicator, ht'])
      (by
        intro t
        exact EReal.coe_ne_bot _)

-- Proof sketch: identify the scalar radial profile of `norm_penalty lam` with the existing owner
-- `nonnegative_linear_penalty lam`, apply the chapter radial proximal theorem to that scalar
-- owner, and substitute the one-dimensional formula
-- `prox[nonnegative_linear_penalty lam] t = {(t - lam)⁺}` from Lemma 6.5. At the origin this
-- gives `{0}` in the trivial space and, in the nontrivial branch, the inner-product-space radial
-- theorem gives the shrinkage `((‖x‖ - lam)⁺ / ‖x‖) • x`; rewriting those regimes yields the
-- compact factor `1 - lam / max ‖x‖ lam` under the source assumption `0 < lam`.
/-- In a real inner product space, the proximal mapping of the norm penalty
`f(x) = λ ‖x‖` at `x`, for `0 < λ`, is the singleton
`{(1 - λ / max ‖x‖ λ) • x}`. -/
theorem prox_norm_penalty_eq_singleton_shrinkage
    (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[norm_penalty lam] x = {(1 - lam / max ‖x‖ lam) • x} := by
  classical
  by_cases hE : Subsingleton E
  ·
    -- Local instance justification (proof-local temporary data): this branch specializes the ambient typeclass to the subsingleton case for the local proof.
    letI : Subsingleton E := hE
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hprox0 : prox[norm_penalty lam] (0 : E) = {(0 : E)} := by
      refine Set.eq_singleton_iff_unique_mem.2 ?_
      constructor
      · rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
        intro y
        have hy : y = 0 := Subsingleton.elim y 0
        simp [hy]
      · intro y hy
        simpa using (Subsingleton.elim y 0)
    simpa [hx0, max_eq_right (le_of_lt hlam)] using hprox0
  ·
    -- Local instance justification (proof-local temporary data): this branch specializes the ambient typeclass to the nontrivial case for the local radial theorem.
    letI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    have hpiece :=
      prox_norm_composition_eq_piecewise
        (nonnegative_linear_penalty lam)
        (isProper_nonnegative_linear_penalty lam)
        (lowerSemicontinuous_nonnegative_linear_penalty lam)
        (isConvex_nonnegative_linear_penalty lam)
        (fun t ht ↦ by simp [nonnegative_linear_penalty_apply, not_le_of_gt ht])
        x
    have hprox :
        prox[norm_penalty lam] x =
          if x = 0 then
            {u : E | ‖u‖ ∈ prox[nonnegative_linear_penalty lam] 0}
          else
            (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty lam] ‖x‖ := by
      calc
        prox[norm_penalty lam] x =
            prox[nonnegative_linear_penalty lam ∘ (norm : E → ℝ)] x := by
          exact congrArg (fun f : E → EReal ↦ prox[f] x)
            (norm_penalty_eq_nonnegative_linear_penalty_comp_norm lam)
        _ = if x = 0 then
              {u : E | ‖u‖ ∈ prox[nonnegative_linear_penalty lam] 0}
            else
              (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty lam] ‖x‖ := hpiece
    rw [hprox]
    by_cases hx : x = 0
    · subst x
      have hzero_posPart : ((-lam)⁺ : ℝ) = 0 := by
        rw [posPart_eq_zero]
        linarith
      have hscalar0 : prox[nonnegative_linear_penalty lam] 0 = {0} := by
        have hscalar0' : prox[nonnegative_linear_penalty lam] 0 = {((-lam)⁺)} := by
          simpa [sub_eq_add_neg] using
            prox_nonnegative_linear_penalty_eq_singleton_posPart_sub lam 0
        simpa [hzero_posPart] using hscalar0'
      have hvector0 : {u : E | ‖u‖ ∈ prox[nonnegative_linear_penalty lam] 0} = {(0 : E)} := by
        ext u
        rw [hscalar0]
        simp
      simpa [max_eq_right (le_of_lt hlam)] using hvector0
    · rw [ite_eq_right hx]
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hscalar :
          ((‖x‖ - lam)⁺ / ‖x‖ : ℝ) = 1 - lam / max ‖x‖ lam := by
        by_cases hle : ‖x‖ ≤ lam
        · rw [posPart_eq_zero.2 (sub_nonpos.mpr hle), zero_div, max_eq_right hle]
          rw [div_self (show lam ≠ 0 by linarith), sub_self]
        · have hlt : lam < ‖x‖ := lt_of_not_ge hle
          rw [posPart_eq_self.2 (sub_nonneg.mpr (le_of_lt hlt)), max_eq_left (le_of_lt hlt)]
          field_simp [hnorm_pos.ne']
      calc
        (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty lam] ‖x‖
            = {(((‖x‖ - lam)⁺ / ‖x‖) • x)} := by
                rw [prox_nonnegative_linear_penalty_eq_singleton_posPart_sub]
                simp
        _ = {(1 - lam / max ‖x‖ lam) • x} := by
              rw [Set.singleton_eq_singleton_iff]
              simp [hscalar]

-- Proof sketch: a singleton-valued proximal formula can be used directly as a membership
-- characterization by rewriting membership in `{y}` as equality to `y`.
/-- In a real inner-product space, membership in the proximal mapping of
`x ↦ lam ‖x‖` is equivalent to equality with its radial shrinkage candidate
for every positive `lam`. -/
@[simp] theorem mem_prox_norm_penalty_iff
    (lam : ℝ) (hlam : 0 < lam) {x u : E} :
    u ∈ prox[norm_penalty lam] x ↔ u = (1 - lam / max ‖x‖ lam) • x := by
  rw [prox_norm_penalty_eq_singleton_shrinkage lam hlam x]
  simp

-- Proof sketch: in the branch `‖x‖ ≤ λ`, the `max` in the shrinkage factor is `λ`, so the
-- coefficient is `1 - λ / λ = 0`.
/-- If `‖x‖ ≤ λ`, then the proximal mapping of `x ↦ λ ‖x‖` collapses to the singleton `{0}`. -/
theorem prox_norm_penalty_eq_singleton_zero_of_norm_le
    (lam : ℝ) (hlam : 0 < lam) (x : E) (hx : ‖x‖ ≤ lam) :
    prox[norm_penalty lam] x = {(0 : E)} := by
  rw [prox_norm_penalty_eq_singleton_shrinkage lam hlam x, Set.singleton_eq_singleton_iff]
  rw [max_eq_right hx, div_self (show lam ≠ 0 by linarith), sub_self, zero_smul]

-- Proof sketch: in the branch `λ < ‖x‖`, the `max` in Example 6.19 is `‖x‖`, so the shrinkage
-- factor simplifies to the usual nonzero-ray coefficient `1 - λ / ‖x‖`.
/-- If `λ < ‖x‖`, then the proximal point is the usual nonzero radial shrinkage
`(1 - λ / ‖x‖) • x`. -/
theorem prox_norm_penalty_eq_singleton_shrinkage_of_lt_norm
    (lam : ℝ) (hlam : 0 < lam) (x : E) (hx : lam < ‖x‖) :
    prox[norm_penalty lam] x = {(1 - lam / ‖x‖) • x} := by
  simpa [max_eq_left (le_of_lt hx)] using prox_norm_penalty_eq_singleton_shrinkage lam hlam x

variable [Nontrivial E]

private theorem prox_nonnegative_linear_penalty_neg_singleton_add_of_nonneg
    (lam t : ℝ) (hlam : 0 < lam) (ht : 0 ≤ t) :
    prox[nonnegative_linear_penalty (-lam)] t = {t + lam} := by
  -- Start from the scalar Chapter 6 proximal formula and simplify the positive part.
  calc
    prox[nonnegative_linear_penalty (-lam)] t = {(t - (-lam))⁺} := by
      simpa using prox_nonnegative_linear_penalty_eq_singleton_posPart_sub (-lam) t
    _ = {t + lam} := by
      rw [Set.singleton_eq_singleton_iff]
      rw [sub_eq_add_neg]
      simp [posPart_eq_self.2 (add_nonneg ht (le_of_lt hlam))]

-- Proof sketch: in a real inner product space, minimize
-- `u ↦ -λ ‖u‖ + (1 / 2) ‖u - x‖^2` by reducing to the radial variable `r = ‖u‖`. For `x ≠ 0`,
-- equality in the triangle inequality forces any minimizer to lie on the ray through `x`, where
-- the scalar problem becomes the proximal problem for `t ↦ -λ t` on `[0, ∞)`, giving the radius
-- `‖x‖ + λ` and hence the unique point `(1 + λ / ‖x‖) • x`. For `x = 0`, the objective depends
-- only on `‖u‖`, so every point with norm `λ` is a minimizer.
open scoped Classical in
/-- For `0 < lam`, the proximal mapping of the negative norm penalty
`x ↦ -lam * ‖x‖` is the sphere of radius `lam` at the origin and the singleton
`{(1 + lam / ‖x‖) • x}` away from the origin. -/
theorem prox_norm_penalty_neg_eq_piecewise (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[norm_penalty (-lam)] x =
      if x = 0 then Metric.sphere 0 lam else {(1 + lam / ‖x‖) • x} := by
  classical
  -- Route correction: specialize the radial composition theorem to
  -- `g = nonnegative_linear_penalty (-lam)` and simplify the scalar proximal sets.
  have hpiece :=
    prox_norm_composition_eq_piecewise
      (nonnegative_linear_penalty (-lam))
      (isProper_nonnegative_linear_penalty (-lam))
      (lowerSemicontinuous_nonnegative_linear_penalty (-lam))
      (isConvex_nonnegative_linear_penalty (-lam))
      (fun t ht ↦ by simp [nonnegative_linear_penalty_apply, not_le_of_gt ht])
      x
  have hprox :
      prox[norm_penalty (-lam)] x =
        if x = 0 then
          {u : E | ‖u‖ ∈ prox[nonnegative_linear_penalty (-lam)] 0}
        else
          (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty (-lam)] ‖x‖ := by
    -- Replace the vector penalty by its scalar radial profile.
    calc
      prox[norm_penalty (-lam)] x =
          prox[nonnegative_linear_penalty (-lam) ∘ (norm : E → ℝ)] x := by
        exact congrArg (fun f : E → EReal ↦ prox[f] x)
          (norm_penalty_eq_nonnegative_linear_penalty_comp_norm (-lam))
      _ = if x = 0 then
            {u : E | ‖u‖ ∈ prox[nonnegative_linear_penalty (-lam)] 0}
          else
            (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty (-lam)] ‖x‖ := hpiece
  rw [hprox]
  by_cases hx : x = 0
  · rw [ite_eq_left hx]
    subst x
    -- At the origin, the scalar proximal radius is `lam`, so the proximal set is the sphere.
    have hscalar0 :
        prox[nonnegative_linear_penalty (-lam)] 0 = {lam} := by
      simpa using prox_nonnegative_linear_penalty_neg_singleton_add_of_nonneg lam 0 hlam le_rfl
    ext u
    rw [hscalar0]
    simp
  · suffices hbranch :
        (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty (-lam)] ‖x‖ =
          {(1 + lam / ‖x‖) • x} by
      simpa [hx] using hbranch
    -- Away from the origin, the scalar prox radius is `‖x‖ + lam` and lifts along the ray of `x`.
    have hscalar :
        prox[nonnegative_linear_penalty (-lam)] ‖x‖ = {‖x‖ + lam} := by
      exact prox_nonnegative_linear_penalty_neg_singleton_add_of_nonneg lam ‖x‖ hlam (norm_nonneg x)
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcoeff : ((‖x‖ + lam) / ‖x‖ : ℝ) = 1 + lam / ‖x‖ := by
      field_simp [hnorm_pos.ne']
    calc
      (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_linear_penalty (-lam)] ‖x‖
          = {(((‖x‖ + lam) / ‖x‖) • x)} := by
              rw [hscalar]
              simp
      _ = {(1 + lam / ‖x‖) • x} := by
            rw [Set.singleton_eq_singleton_iff]
            simp [hcoeff]

-- Proof sketch: specialize the source-facing piecewise formula to `x = 0`, where the `if`
-- reduces to the sphere branch.
/-- At the origin, the proximal mapping of `x ↦ -lam ‖x‖` is exactly the sphere of radius `lam`. -/
@[simp] theorem prox_norm_penalty_neg_at_zero (lam : ℝ) (hlam : 0 < lam) :
    prox[norm_penalty (-lam)] (0 : E) = Metric.sphere 0 lam := by
  simpa using prox_norm_penalty_neg_eq_piecewise lam hlam (0 : E)

-- Proof sketch: rewrite by `prox_norm_penalty_neg_at_zero`; membership in the sphere centered at
-- `0` is exactly the norm constraint `‖u‖ = lam`.
/-- A vector belongs to `prox[norm_penalty (-lam)] 0` exactly when it has norm `lam`. -/
@[simp] theorem mem_prox_norm_penalty_neg_at_zero_iff
    (lam : ℝ) (hlam : 0 < lam) {u : E} :
    u ∈ prox[norm_penalty (-lam)] (0 : E) ↔ ‖u‖ = lam := by
  rw [prox_norm_penalty_neg_at_zero lam hlam]
  simp

-- Proof sketch: specialize the source-facing piecewise formula away from the origin, where the
-- `if` reduces to the singleton branch.
/-- Away from the origin, the proximal mapping of `x ↦ -lam ‖x‖` is the singleton
`{(1 + lam / ‖x‖) • x}`. -/
theorem prox_norm_penalty_neg_of_ne_zero
    (lam : ℝ) (hlam : 0 < lam) {x : E} (hx : x ≠ 0) :
    prox[norm_penalty (-lam)] x = {(1 + lam / ‖x‖) • x} := by
  simpa [hx] using prox_norm_penalty_neg_eq_piecewise lam hlam x

-- Proof sketch: rewrite by `prox_norm_penalty_neg_of_ne_zero`; membership in a singleton is
-- equality with its center.
/-- Away from the origin, a vector belongs to `prox[norm_penalty (-lam)] x` exactly when it equals
the unique proximal point `(1 + lam / ‖x‖) • x`. -/
@[simp] theorem mem_prox_norm_penalty_neg_of_ne_zero_iff
    (lam : ℝ) (hlam : 0 < lam) {x u : E} (hx : x ≠ 0) :
    u ∈ prox[norm_penalty (-lam)] x ↔ u = (1 + lam / ‖x‖) • x := by
  rw [prox_norm_penalty_neg_of_ne_zero lam hlam hx]
  simp

end

end

end
