module

public import ReasLib.Analysis.MetricSpace.LimitAlongSet
public import ReasLib.Algebra.Order.Ring.Abs
public import ReasLib.Analysis.SpecialFunctions.SinInv
public import Mathlib.Data.Set.Restrict
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open Filter Topology LimitAlongSet

section Chap03
section Section01

variable (S A : Set ℝ) (f g h : ℝ → ℝ) (c L Lf Lg a b ε α : ℝ) (n : ℕ)

/- Definition 3.1.1: A cluster point has another point of S in every centered open interval. -/
#check (LimitAlongSet.accPt_principal_iff_Ioo S c :
  AccPt c (𝓟 S) ↔ ∀ ⦃ε : ℝ⦄, 0 < ε →
    ((Set.Ioo (c - ε) (c + ε) ∩ S) \ {c}).Nonempty)

/- Accumulation is adherence to the punctured set. -/
#check (LimitAlongSet.accPt_principal_iff_mem_closure_diff S c :
  AccPt c (𝓟 S) ↔ c ∈ closure (S \ {c}))

/- Proposition 3.1.2: Cluster points are limits of sequences in S avoiding the point. -/
#check (LimitAlongSet.accPt_principal_iff_exists_seq_tendsto S c :
  AccPt c (𝓟 S) ↔ ∃ u : ℕ → ℝ,
    (∀ n, u n ∈ S ∧ u n ≠ c) ∧ Tendsto u atTop (𝓝 c))

/- Definition 3.1.3: A limit within S includes accumulation and the full punctured epsilon–delta condition. -/
#check (LimitAlongSet.isLimitAlong_punctured_iff_epsdelta S f c L :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L ↔
    AccPt c (𝓟 S) ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε)

#check (LimitAlongSet.exists_mem_near_accPt (S := S) (c := c) (δ := ε) :
  AccPt c (𝓟 S) → 0 < ε → ∃ x ∈ S, x ≠ c ∧ |x - c| < ε)

#check (Real.abs_sub_lt_of_add (a := a) (b := b) (c := c) (ε := ε) :
  |a - b| < ε / 2 → |b - c| < ε / 2 → |a - c| < ε)

#check (Set.mem_diff_singleton (s := S) (a := a) (b := c) :
  a ∈ S \ {c} ↔ a ∈ S ∧ a ≠ c)

#check (LimitAlongSet.IsLimitAlong.tendsto_restrict (E := S \ {c}) (f := f) (c := c) (L := L) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L →
    Tendsto f (𝓝[S \ {c}] c) (𝓝 L))

#check ((Metric.tendsto_nhdsWithin_nhds (s := S \ {c}) (f := f) (a := c) (b := L)).mp :
  Tendsto f (𝓝[S \ {c}] c) (𝓝 L) →
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : ℝ⦄, x ∈ S \ {c} → dist x c < δ → dist (f x) L < ε)

#check ((LimitAlongSet.isLimitAlong_restrict_iff_tendsto (S \ {c}) f c L).trans
    (and_congr (LimitAlongSet.accPt_principal_iff_mem_closure_diff S c).symm Iff.rfl) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L ↔
    AccPt c (𝓟 S) ∧ Tendsto f (𝓝[S \ {c}] c) (𝓝 L))

/- Proposition 3.1.4: A limit within a set is unique. -/
#check (LimitAlongSet.limit_along_unique (S \ {c}) ((S \ {c}).restrict f) c Lf Lg :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lf →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lg → Lf = Lg)

#check (Real.abs_le_of_abs_sub_lt_one (x := a) (c := c) :
  |a - c| < 1 → |a| ≤ |c| + 1)

#check (Real.abs_sq_sub_bound (x := a) (c := c) :
  |a - c| < 1 → |a ^ 2 - c ^ 2| ≤ (2 * |c| + 1) * |a - c|)

/- Example 3.1.5: The limit of the square function at c is c squared. -/
#check (continuousAt_pow (M := ℝ) 2 (x := c) :
  Tendsto (fun x : ℝ => x ^ 2) (𝓝 c) (𝓝 (c ^ 2)))

/-- Example 3.1.6: The piecewise function on `[0, 1)` given by `f x = x` for
`x > 0` and `f 0 = 1` satisfies `f ⟶ 0` as `x → 0` within `[0, 1)`, even though
`f 0 = 1`. -/
noncomputable def limitValueDiff (x : ℝ) : ℝ :=
  if x = 0 then 1 else x

lemma limitValueDiff_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    limitValueDiff x = x := by
  classical
  simp [limitValueDiff, hx]

lemma limitValueDiff_eq_self_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : limitValueDiff x = x := by
  have hx₀ : x ≠ 0 := ne_of_gt hx.1
  exact limitValueDiff_of_ne_zero hx₀

lemma abs_limitValueDiff_eq_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |limitValueDiff x| = x := by
  classical
  have hx_nonneg : (0 : ℝ) ≤ x := le_of_lt hx.1
  simp [limitValueDiff_eq_self_of_mem_Ioo hx, abs_of_nonneg hx_nonneg]

/-- The limit of `limitValueDiff` at `0` within `(0, 1)` (the punctured part of `[0, 1)`)
is `0`. -/
lemma tendsto_limitValueDiff :
    Tendsto limitValueDiff (𝓝[Set.Ioo 0 1] 0) (𝓝 (0 : ℝ)) := by
  refine (Metric.tendsto_nhdsWithin_nhds : _).2 ?_
  intro ε hε
  refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro x hx_mem hx_dist
  have hx_abs :
      |x| < min ε 1 := by
        simpa [Real.dist_eq, sub_eq_add_neg] using hx_dist
  have hx_lt_eps : x < ε := by
    have hx_nonneg : (0 : ℝ) ≤ x := le_of_lt hx_mem.1
    have hx_abs_eq : |x| = x := abs_of_nonneg hx_nonneg
    have hx_abs_lt : |x| < ε :=
      lt_of_lt_of_le hx_abs (min_le_left _ _)
    simpa [hx_abs_eq] using hx_abs_lt
  have habs : |limitValueDiff x| < ε := by
    simpa [abs_limitValueDiff_eq_of_mem_Ioo hx_mem] using hx_lt_eps
  simpa [Real.dist_eq, sub_eq_add_neg] using habs

/-- The value of `limitValueDiff` at `0` is `1`, differing from the limit. -/
lemma limitValueDiff_zero : limitValueDiff 0 = (1 : ℝ) := by
  classical
  simp [limitValueDiff]

/- Lemma 3.1.7: A nonvacuous limit is characterized by all real sequences in the punctured set. -/
#check (LimitAlongSet.isLimitAlong_iff_sequence (S \ {c}) ((S \ {c}).restrict f) c L :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L ↔
    c ∈ closure (S \ {c}) ∧
      ∀ u : ℕ → ↥(S \ {c}),
        Tendsto (fun n => (u n : ℝ)) atTop (𝓝 c) →
          Tendsto (fun n => f (u n)) atTop (𝓝 L))

#check ((LimitAlongSet.isLimitAlong_iff_sequence (S \ {c}) ((S \ {c}).restrict f) c L).trans
    (and_congr (LimitAlongSet.accPt_principal_iff_mem_closure_diff S c).symm (by
      constructor
      · intro hs u hu ht
        exact hs (fun n => ⟨u n, hu n⟩) ht
      · intro hs u ht
        exact hs (fun n => (u n : ℝ)) (fun n => (u n).property) ht)) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L ↔
    AccPt c (𝓟 S) ∧
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Tendsto u atTop (𝓝 c) →
        Tendsto (fun n => f (u n)) atTop (𝓝 L))

#check (Real.sinInvSeq : ℕ → ℝ)
#check (Eq.refl (1 / (Real.pi * (n : ℝ) + Real.pi / 2)) :
  Real.sinInvSeq n = 1 / (Real.pi * (n : ℝ) + Real.pi / 2))
#check (one_div_pos.mp (Real.sinInvSeq_pos n) :
  0 < Real.pi * (n : ℝ) + Real.pi / 2)
#check (Real.sinInvSeq_pos n : 0 < Real.sinInvSeq n)
#check (Real.sinInvSeq_ne_zero n : Real.sinInvSeq n ≠ 0)
#check (Real.sinInvSeq_eq n :
  Real.sinInvSeq n = (1 / Real.pi) * (1 / ((n : ℝ) + (1 / 2 : ℝ))))
#check (Real.sin_inv_seq_tendsto : Tendsto Real.sinInvSeq atTop (𝓝 (0 : ℝ)))
#check (Real.sin_inv_seq_values n : Real.sin (1 / Real.sinInvSeq n) = (-1 : ℝ) ^ n)
#check (Eq.trans (congrArg Real.sin (one_div (Real.sinInvSeq n))).symm
    (Real.sin_inv_seq_values n) : Real.sin ((Real.sinInvSeq n)⁻¹) = (-1 : ℝ) ^ n)
#check (Real.not_exists_tendsto_neg_one_pow :
  ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 L))

variable {v : ℕ → ℝ}
#check (Real.tendsto_mul_sin_inv_zero.comp (f := v) :
  Tendsto v atTop (𝓝 (0 : ℝ)) →
    Tendsto (fun n => v n * Real.sin (1 / v n)) atTop (𝓝 (0 : ℝ)))

/- Example 3.1.8: Sine of the reciprocal has no punctured limit at zero. -/
#check (Real.not_exists_tendsto_sin_inv_zero :
  ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => Real.sin (1 / x)) (𝓝[≠] 0) (𝓝 L))

/- Example 3.1.8: The product x * sin (1 / x) has limit zero at zero. -/
#check (Real.tendsto_mul_sin_inv_zero :
  Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
#check (LimitAlongSet.isLimitAlong_restrict_iff_tendsto
    (Set.univ \ {(0 : ℝ)}) (fun x : ℝ => x * Real.sin (1 / x)) 0 0 |>.mpr
    ⟨by simp [Set.diff_eq],
      Real.tendsto_mul_sin_inv_zero.mono_left nhdsWithin_le_nhds⟩ :
  IsLimitAlong (Set.univ \ {(0 : ℝ)})
    ((Set.univ \ {(0 : ℝ)}).restrict (fun x : ℝ => x * Real.sin (1 / x))) 0 0)

variable {u w : ℕ → ℝ}
#check (le_of_tendsto_of_tendsto' (b := atTop) (f := u) (g := w) (a₁ := Lf) (a₂ := Lg) :
  Tendsto u atTop (𝓝 Lf) → Tendsto w atTop (𝓝 Lg) →
    (∀ n, u n ≤ w n) → Lf ≤ Lg)

/- Corollary 3.1.9: Pointwise order on the punctured set is preserved by limits. -/
#check (LimitAlongSet.IsLimitAlong.le (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (g := (S \ {c}).restrict g) (Lf := Lf) (Lg := Lg) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lf →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict g) c Lg →
    (∀ x : ↥(S \ {c}), f x ≤ g x) → Lf ≤ Lg)

/- Corollary 3.1.10: A limit stays between bounds valid on the punctured set. -/
#check (LimitAlongSet.IsLimitAlong.mem_Icc (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (L := L) (a := a) (b := b) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L →
    (∀ x : ↥(S \ {c}), a ≤ f x ∧ f x ≤ b) → a ≤ L ∧ L ≤ b)

/- Corollary 3.1.11: A function squeezed between two functions with limit L also has limit L. -/
#check (LimitAlongSet.IsLimitAlong.squeeze (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (g := (S \ {c}).restrict g)
    (h := (S \ {c}).restrict h) (L := L) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict h) c L →
    (∀ x : ↥(S \ {c}), f x ≤ g x) → (∀ x : ↥(S \ {c}), g x ≤ h x) →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict g) c L)

/- Corollary 3.1.12: Limits preserve addition, subtraction, multiplication, and division with both nonvanishing assumptions. -/
#check (LimitAlongSet.IsLimitAlong.add (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (g := (S \ {c}).restrict g) (Lf := Lf) (Lg := Lg) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lf →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict g) c Lg →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict (fun x => f x + g x)) c (Lf + Lg))

#check (LimitAlongSet.IsLimitAlong.sub (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (g := (S \ {c}).restrict g) (Lf := Lf) (Lg := Lg) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lf →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict g) c Lg →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict (fun x => f x - g x)) c (Lf - Lg))

#check (LimitAlongSet.IsLimitAlong.mul (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (g := (S \ {c}).restrict g) (Lf := Lf) (Lg := Lg) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lf →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict g) c Lg →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict (fun x => f x * g x)) c (Lf * Lg))

#check (LimitAlongSet.IsLimitAlong.div (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (g := (S \ {c}).restrict g) (Lf := Lf) (Lg := Lg) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c Lf →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict g) c Lg →
    (∀ x : ↥(S \ {c}), g x ≠ 0) → Lg ≠ 0 →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict (fun x => f x / g x)) c (Lf / Lg))

/- Corollary 3.1.13: Absolute value preserves the limit. -/
#check (LimitAlongSet.IsLimitAlong.abs (E := S \ {c}) (c := c)
    (f := (S \ {c}).restrict f) (L := L) :
  IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L →
    IsLimitAlong (S \ {c}) ((S \ {c}).restrict (fun x => |f x|)) c |L|)

variable (hAS : A ⊆ S) (fS : S → ℝ)

/- Definition 3.1.14: Restriction to A sends x to f applied to the same point viewed in S. -/
#check (Set.restrict₂_def (π := fun _ : ℝ => ℝ) hAS :
  Set.restrict₂ (π := fun _ : ℝ => ℝ) hAS =
    fun (k : S → ℝ) (x : A) => k ⟨x.1, hAS x.property⟩)
#check (Set.restrict₂ (π := fun _ : ℝ => ℝ) hAS fS : A → ℝ)

/- Proposition 3.1.15(i): Local agreement of punctured sets preserves accumulation. -/
#check (LimitAlongSet.accPt_principal_iff_of_local_agree (S := S) (A := A) (c := c) (α := α) :
  0 < α →
    (A \ {c}) ∩ Set.Ioo (c - α) (c + α) = (S \ {c}) ∩ Set.Ioo (c - α) (c + α) →
    (AccPt c (𝓟 A) ↔ AccPt c (𝓟 S)))

/- The ε–δ condition for the limit within `S` implies the corresponding
condition within `A` provided the sets coincide on a punctured neighborhood of
`c`. -/
#check (LimitAlongSet.limitWithin_imp_of_local_agree
    (S := S) (A := A) (c := c) (α := α) (L := L) (f := f) :
  0 < α →
    (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
      (S \ {c}) ∩ Set.Ioo (c - α) (c + α) →
    (∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε) →
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ A → x ≠ c → |x - c| < δ → |f x - L| < ε)

/- Proposition 3.1.15(ii): Local agreement preserves the nonvacuous punctured limit. -/
#check (LimitAlongSet.isLimitAlong_punctured_iff_of_local_agree
    (S := S) (A := A) (c := c) (α := α) (L := L) (f := f) :
  0 < α →
    (A \ {c}) ∩ Set.Ioo (c - α) (c + α) = (S \ {c}) ∩ Set.Ioo (c - α) (c + α) →
    AccPt c (𝓟 S) →
    (IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L ↔
      IsLimitAlong (A \ {c}) ((A \ {c}).restrict f) c L))

/- Definition 3.1.16: The right-hand limit restricts the approach set to S ∩ (c, ∞). -/
#check (LimitAlongSet.isLimitAlong_punctured_iff_epsdelta (S ∩ Set.Ioi c) f c L :
  IsLimitAlong ((S ∩ Set.Ioi c) \ {c}) (((S ∩ Set.Ioi c) \ {c}).restrict f) c L ↔
    AccPt c (𝓟 (S ∩ Set.Ioi c)) ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ S ∩ Set.Ioi c → x ≠ c → |x - c| < δ → |f x - L| < ε)
#check (Set.diff_singleton_eq_self (s := S ∩ Set.Ioi c) (a := c) (by simp) :
  (S ∩ Set.Ioi c) \ {c} = S ∩ Set.Ioi c)

/- Definition 3.1.16: The left-hand limit restricts the approach set to S ∩ (-∞, c). -/
#check (LimitAlongSet.isLimitAlong_punctured_iff_epsdelta (S ∩ Set.Iio c) f c L :
  IsLimitAlong ((S ∩ Set.Iio c) \ {c}) (((S ∩ Set.Iio c) \ {c}).restrict f) c L ↔
    AccPt c (𝓟 (S ∩ Set.Iio c)) ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ S ∩ Set.Iio c → x ≠ c → |x - c| < δ → |f x - L| < ε)
#check (Set.diff_singleton_eq_self (s := S ∩ Set.Iio c) (a := c) (by simp) :
  (S ∩ Set.Iio c) \ {c} = S ∩ Set.Iio c)

#check ((LimitAlongSet.isLimitAlong_restrict_iff_tendsto (S ∩ Set.Ioi c) f c L).trans
    (and_congr (by
      simpa only [Set.diff_singleton_eq_self (show c ∉ S ∩ Set.Ioi c by simp)] using
        (LimitAlongSet.accPt_principal_iff_mem_closure_diff (S ∩ Set.Ioi c) c).symm) Iff.rfl) :
  IsLimitAlong (S ∩ Set.Ioi c) ((S ∩ Set.Ioi c).restrict f) c L ↔
    AccPt c (𝓟 (S ∩ Set.Ioi c)) ∧ Tendsto f (𝓝[S ∩ Set.Ioi c] c) (𝓝 L))
#check ((LimitAlongSet.isLimitAlong_restrict_iff_tendsto (S ∩ Set.Iio c) f c L).trans
    (and_congr (by
      simpa only [Set.diff_singleton_eq_self (show c ∉ S ∩ Set.Iio c by simp)] using
        (LimitAlongSet.accPt_principal_iff_mem_closure_diff (S ∩ Set.Iio c) c).symm) Iff.rfl) :
  IsLimitAlong (S ∩ Set.Iio c) ((S ∩ Set.Iio c).restrict f) c L ↔
    AccPt c (𝓟 (S ∩ Set.Iio c)) ∧ Tendsto f (𝓝[S ∩ Set.Iio c] c) (𝓝 L))

/- Proposition 3.1.17: When both one-sided sets accumulate, S accumulates and the punctured limit equals the conjunction of the one-sided limits. -/
#check (LimitAlongSet.isLimitAlong_punctured_iff_left_right (S := S) (c := c) (L := L) (f := f) :
  AccPt c (𝓟 (S ∩ Set.Iio c)) → AccPt c (𝓟 (S ∩ Set.Ioi c)) →
    AccPt c (𝓟 S) ∧
      (IsLimitAlong (S \ {c}) ((S \ {c}).restrict f) c L ↔
        IsLimitAlong (S ∩ Set.Iio c) ((S ∩ Set.Iio c).restrict f) c L ∧
        IsLimitAlong (S ∩ Set.Ioi c) ((S ∩ Set.Ioi c).restrict f) c L))

end Section01
end Chap03
