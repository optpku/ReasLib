/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
public import ReasLib.Analysis.Convex.LinearImage
public import ReasLib.Topology.Semicontinuity.Envelope
import Mathlib.Tactic

/-!
# Directional derivatives of the concave section

Negating a first-variable section and reflecting its argument turns
its reflected one-sided directional derivative into the directional
derivative of a convex function. At a finite base value this derivative
is convex, and its convex closure is the support function of the
first-section supergradients. When that set is nonempty, the same
support function is obtained from the closure of the extended epigraph.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 35.
-/

@[expose] public noncomputable section

namespace Bifunction
open scoped Pointwise
attribute [local instance] Classical.propDecidable

/-- The directional difference quotient of an extended-real saddle function at `(u, v)` in the
direction `(u', v')`. -/
noncomputable def directionalDifferenceQuotient {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E → F → EReal) (u : E) (v : F) (u' : E) (v' : F) (t : ℝ) : EReal :=
  (K (u + t • u') (v + t • v') - K u v) / (t : EReal)

/-- If `K` is a saddle function on `ℝ^m × ℝ^n` and is finite at `(u, v)`, then
`L` is the one-sided directional derivative of `K` at `(u, v)` with respect to `(u', v')` when
the directional difference quotient tends to `L` as `λ ↓ 0`. -/
def HasDirectionalLimit {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E → F → EReal) (u : E) (v : F) (u' : E) (v' : F) (L : EReal) : Prop :=
  K u v ≠ (⊤ : EReal) ∧
    K u v ≠ (⊥ : EReal) ∧
    Filter.Tendsto
      (directionalDifferenceQuotient K u v u' v')
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds L)

/-- Supporting vectors of the concave first slice. -/
def firstSupergradients {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Set (Fin m → ℝ) :=
  {uStar | ∀ u' : Fin m → ℝ, K u' v ≤ K u v + ((∑ i : Fin m, uStar i * (u' i - u i)) : EReal)}

/-- The first-variable directional derivative function attached to a saddle kernel at `(u, v)`,
defined by `u' ↦ -K'(u, v; -u', 0)` using the infimum of all admissible directional-derivative
values. -/
noncomputable def reflectedDirectionalDerivative {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (Fin m → ℝ) → EReal :=
  fun u' => -sInf {L : EReal | HasDirectionalLimit K u v (-u') 0 L}

/-- The lower semicontinuous hull of an extended-real-valued function, realized by the closure of
its epigraph. -/
noncomputable def extendedEpigraphEnvelope {α : Type*} [TopologicalSpace α]
    (f : α → EReal) : α → EReal :=
  fun x => sInf {r : EReal | (x, r) ∈ closure {p : α × EReal | f p.1 ≤ p.2}}

/-- the reflected first slice `x ↦ -K (-x) v` is convex, because the
saddle hypothesis already gives convexity of `x ↦ -K x v` and the involution `x ↦ -x` is linear.
-/
theorem convex_reflectedFirstSlice
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : (∀ b, ConvexFunction (fun a => -K a b)))
    (v : Fin n → ℝ) :
    ConvexFunction (fun x : Fin m → ℝ => -K (-x) v) := by
  -- Start from the convexity of the unrecentered first slice supplied by the saddle hypothesis.
  have hslice : ConvexFunction (fun x : Fin m → ℝ => -K x v) := by
    simpa using hSaddle v
  have hconvOn :
      ConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun x : Fin m → ℝ => -K (-x) v) := by
    -- Precomposing by the linear involution `x ↦ -x` preserves convexity on the whole space.
    simpa using
      (convexFunctionOn_precomp_linearMap
        (A := (-LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))
        (g := fun x : Fin m → ℝ => -K x v) (by simpa [ConvexFunction] using hslice))
  -- The ambient domain is `Set.univ`, so convexity-on-univ is ordinary convexity.
  simpa [ConvexFunction] using hconvOn

/-- recentering the first slice at `-u` does not change the finiteness of
the base value, because the reflected slice still evaluates to `-K u v`. -/
theorem finite_reflectedFirstSlice
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal)) :
    (fun x : Fin m → ℝ => -K (-x) v) (-u) ≠ (⊤ : EReal) ∧
      (fun x : Fin m → ℝ => -K (-x) v) (-u) ≠ (⊥ : EReal) := by
  -- Negation swaps `⊤` and `⊥`, so the reflected slice is finite exactly when `K u v` is finite.
  exact ⟨by simpa using hFinite.2, by simpa using hFinite.1⟩

/-- after recentering the first slice by `x ↦ -x`, the textbook
first-variable directional derivative function is exactly the ordinary upper directional derivative
of the convex slice `x ↦ -K (-x) v` at the base point `-u`. -/
private lemma recenteredFirstSlice_directionalDerivative
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : (∀ b, ConvexFunction (fun a => -K a b)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (u' : Fin m → ℝ) :
    reflectedDirectionalDerivative K u v u' =
      upperDirectionalDerivativeAt (fun x => -K (-x) v) (-u) u' := by
  let g : (Fin m → ℝ) → EReal := fun x => -K (-x) v
  have hg : ConvexFunction g := by
    -- Reuse the reflected-slice convexity private lemma so the recentering argument stays isolated.
    simpa [g] using convex_reflectedFirstSlice (K := K) hSaddle v
  have hgu : g (-u) ≠ (⊤ : EReal) ∧ g (-u) ≠ (⊥ : EReal) := by
    -- Reuse the reflected-base finiteness private lemma so the limit argument only handles derivatives.
    simpa [g] using
      finite_reflectedFirstSlice (K := K) (u := u) (v := v) hFinite
  let S : Set EReal := {L : EReal | HasDirectionalLimit K u v (-u') 0 L}
  have hright :
      Filter.Tendsto
        (directionalDifferenceQuotientAt g (-u) u')
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (upperDirectionalDerivativeAt g (-u) u')) :=
    (convex_directionalDerivative_monotone_exists_and_sublinear g hg (-u) hgu).1 u' |>.2.1
  have hneg :
      Filter.Tendsto
        (fun t : ℝ => -directionalDifferenceQuotientAt g (-u) u' t)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (-upperDirectionalDerivativeAt g (-u) u')) := by
    -- Negating the convex-slice quotient recovers the sign convention of `φ(u') = -K'(u,v;-u',0)`.
    simpa using hright.neg
  have hEventuallyEq :
      (fun t : ℝ => directionalDifferenceQuotient K u v (-u') 0 t) =ᶠ[
        nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))]
        (fun t : ℝ => -directionalDifferenceQuotientAt g (-u) u' t) := by
    -- Unfolding the two quotients shows that the saddle quotient is literally the negated slice
    -- quotient after the recentering `x ↦ -x`.
    filter_upwards with t
    symm
    rw [directionalDifferenceQuotientAt, directionalDifferenceQuotient,
      EReal.div_eq_inv_mul, neg_mul_eq_mul_neg]
    rw [EReal.neg_sub (Or.inr hgu.2) (Or.inr hgu.1)]
    rw [← EReal.div_eq_inv_mul]
    simp [g, sub_eq_add_neg, add_comm]
  have hmem : -upperDirectionalDerivativeAt g (-u) u' ∈ S := by
    -- The recentered slice derivative produces a concrete witness in the defining infimum set.
    refine ⟨hFinite.1, hFinite.2, ?_⟩
    simpa [S] using Filter.Tendsto.congr' hEventuallyEq.symm hneg
  have hunique : ∀ L ∈ S, L = -upperDirectionalDerivativeAt g (-u) u' := by
    intro L hL
    rcases hL with ⟨_, _, hLlim⟩
    -- Both candidates are limits of the same quotient family, so uniqueness of limits identifies them.
    exact tendsto_nhds_unique hLlim (Filter.Tendsto.congr' hEventuallyEq.symm hneg)
  have hS_nonempty : S.Nonempty := ⟨-upperDirectionalDerivativeAt g (-u) u', hmem⟩
  have hsInf_eq : sInf S = -upperDirectionalDerivativeAt g (-u) u' := by
    -- Since the defining set is a singleton up to equality, its infimum is that unique value.
    refine le_antisymm ?_ ?_
    · exact sInf_le hmem
    · exact le_csInf hS_nonempty (by intro L hL; rw [hunique L hL])
  calc
    reflectedDirectionalDerivative K u v u' = -sInf S := by
      rfl
    _ = -(-upperDirectionalDerivativeAt g (-u) u') := by
      rw [hsInf_eq]
    _ = upperDirectionalDerivativeAt g (-u) u' := by
      simp

/-- the whole textbook first-variable directional-derivative function is
exactly the Chapter 23 directional derivative of the reflected first slice at `-u`. -/
theorem reflectedDerivative_eq_sliceDerivative
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : (∀ b, ConvexFunction (fun a => -K a b)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal)) :
    reflectedDirectionalDerivative K u v =
      upperDirectionalDerivativeAt (fun x => -K (-x) v) (-u) := by
  -- Upgrade the pointwise recentering identity to an equality of functions.
  funext u'
  exact
    recenteredFirstSlice_directionalDerivative
      (K := K) hSaddle (u := u) (v := v) hFinite u'

/-- membership in the Euclidean subdifferential of the reflected slice is
exactly the textbook first-partial supporting inequality. -/
theorem mem_subgradient_iff_mem_firstSupergradients
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ} {uStar : Fin m → ℝ} :
    dotProductEquiv ℝ (Fin m) uStar ∈ subgradientInequalitySet (fun x => -K (-x) v) (-u) ↔
      uStar ∈ firstSupergradients K u v := by
  have hsumTransport : ∀ w : Fin m → ℝ,
      (((∑ i : Fin m, uStar i * (w i - u i) : ℝ)) : EReal) =
        ∑ i : Fin m, (((uStar i : ℝ) : EReal) * ((((w i - u i : ℝ)) : EReal))) := by
    intro w
    classical
    -- Expand the real sum term-by-term so it matches the `EReal` sum used in the file.
    refine Finset.induction_on Finset.univ ?_ ?_
    · simp
    · intro i s hi hs
      simp [hi, hs, EReal.coe_add, EReal.coe_mul]
  have hreflectedDot : ∀ w : Fin m → ℝ,
      ((dotProductEquiv ℝ (Fin m) uStar) ((-w) - -u) : ℝ) =
        -(∑ i : Fin m, uStar i * (w i - u i) : ℝ) := by
    intro w
    -- The reflected increment contributes the negative of the ordinary first-variable pairing.
    simp [dotProductEquiv_apply_apply, dotProduct, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]
  constructor
  · intro hu
    rw [mem_subgradientInequalitySet] at hu
    intro u'
    -- Evaluate the reflected-slice subgradient inequality at the reflected test point `-u'`.
    have hineq := hu (-u')
    have hraw :
        -K u' v ≥ -K u v +
          (((dotProductEquiv ℝ (Fin m) uStar) ((-u') - -u) : ℝ) : EReal) := by
      simpa [dotProductEquiv_apply_apply] using hineq
    let a : EReal := (((dotProductEquiv ℝ (Fin m) uStar) ((-u') - -u) : ℝ) : EReal)
    -- Move the inequality back across negation so that it points in the textbook direction.
    have hneg :
        K u' v ≤ -(a + -K u v) := by
      simpa [a, add_comm, add_left_comm, add_assoc] using (EReal.le_neg.2 hraw)
    have hsum :
        -(a + -K u v) =
          K u v + (((∑ i : Fin m, uStar i * (u' i - u i) : ℝ)) : EReal) := by
      have hbot : a ≠ (⊥ : EReal) := by
        simp [a]
      have htop : a ≠ (⊤ : EReal) := by
        exact EReal.coe_ne_top _
      -- The reflected pairing equals the negative of the ordinary first-variable pairing.
      calc
        -(a + -K u v) = -a - (-K u v) := by
          simpa using EReal.neg_add (Or.inl hbot) (Or.inl htop)
        _ = -a + K u v := by
          simp [sub_eq_add_neg]
        _ = K u v + (((∑ i : Fin m, uStar i * (u' i - u i) : ℝ)) : EReal) := by
          have ha :
              a = (((-(∑ i : Fin m, uStar i * (u' i - u i) : ℝ)) : ℝ) : EReal) := by
            simpa [a] using
              congrArg (fun r : ℝ => (r : EReal)) (hreflectedDot (w := u'))
          rw [add_comm]
          rw [ha]
          simp
    have hneg' :
        K u' v ≤ K u v + (((∑ i : Fin m, uStar i * (u' i - u i) : ℝ)) : EReal) := by
      simpa [hsum] using hneg
    simpa [firstSupergradients, hsumTransport (w := u')] using hneg'
  · intro hu
    rw [mem_subgradientInequalitySet]
    intro z
    -- Apply the textbook inequality to the reflected point `-z`.
    have hineq0 := hu (-z)
    have hsumNeg :
        (((∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : EReal) =
          ∑ i : Fin m, (((uStar i : ℝ) : EReal) * ((↑((-z) i) : EReal) - ↑(u i))) := by
      calc
        (((∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : EReal) =
            ∑ i : Fin m, (((uStar i : ℝ) : EReal) * (((( (-z) i - u i : ℝ)) : EReal))) := by
              simpa using hsumTransport (w := -z)
        _ = ∑ i : Fin m, (((uStar i : ℝ) : EReal) * ((↑((-z) i) : EReal) - ↑(u i))) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp
    have hineq :
        K (-z) v ≤ K u v + (((∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : EReal) := by
      have hshape :
          K u v +
              ∑ i : Fin m, (((uStar i : ℝ) : EReal) * ((↑((-z) i) : EReal) - ↑(u i))) =
            K u v + (((∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : EReal) := by
        rw [hsumNeg]
      exact hshape ▸ hineq0
    let a : EReal := (((dotProductEquiv ℝ (Fin m) uStar) (z - -u) : ℝ) : EReal)
    have hrewrite :
        K (-z) v ≤ -(a + -K u v) := by
      calc
        K (-z) v ≤ K u v + (((∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : EReal) := hineq
        _ = -(a + -K u v) := by
          have hbot : a ≠ (⊥ : EReal) := by
            simp [a]
          have htop : a ≠ (⊤ : EReal) := by
            exact EReal.coe_ne_top _
          -- The reflected increment again becomes the negative of the ordinary pairing.
          calc
            K u v + (((∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : EReal) = -a + K u v := by
              have ha :
                  a = (((-(∑ i : Fin m, uStar i * (((-z) i) - u i) : ℝ)) : ℝ) : EReal) := by
                simpa [a] using
                  congrArg (fun r : ℝ => (r : EReal)) (hreflectedDot (w := -z))
              rw [add_comm]
              rw [ha]
              simp
            _ = -a - (-K u v) := by
              simp [sub_eq_add_neg]
            _ = -(a + -K u v) := by
              simpa using (EReal.neg_add (Or.inl hbot) (Or.inl htop)).symm
    -- Pull the inequality across `EReal.le_neg` to recover the reflected subgradient form.
    have hfinal : a + -K u v ≤ -K (-z) v := (EReal.le_neg).1 hrewrite
    simpa [a, dotProductEquiv_apply_apply, add_comm, add_left_comm, add_assoc] using hfinal

/-- the Euclidean subdifferential of the recentered convex slice
`x ↦ -K (-x) v` at `-u` is exactly the first partial subdifferential `∂₁ K(u, v)`. -/
theorem subgradient_eq_firstSupergradients
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ} :
    ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (fun x => -K (-x) v) (-u)) =
      firstSupergradients K u v := by
  ext uStar
  -- After the pointwise sign normalization, the set equality is just extensionality.
  exact mem_subgradient_iff_mem_firstSupergradients
    (K := K) (u := u) (v := v) (uStar := uStar)

/-- after identifying the slice subdifferential with `∂₁ K(u, v)`, the
Chapter 23 support value is exactly the textbook support function of the first partial
subdifferential. -/
theorem reflectedSupport_eq_firstSupport {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u v} : subdifferentialSupportAt (fun x => -K (-x) v) (-u) =
      SupportFunction.coordinate (firstSupergradients K u v) := by
  rw [← subgradient_eq_firstSupergradients (K := K) (u := u) (v := v)]
  funext y
  exact (ERealConvex.coordinateSupport_subdiff _ _ _).symm

/-- restricting a closure computation to an open neighborhood of the base
point does not change membership, so localizing to the finite-height `EReal` range is legitimate. -/
private lemma mem_closure_inter_open_iff
    {α : Type*} [TopologicalSpace α]
    {s t : Set α} {x : α}
    (hx : x ∈ t) (ht : IsOpen t) :
    x ∈ closure s ↔ x ∈ closure (s ∩ t) := by
  constructor
  · intro hs
    -- Intersect the neighborhood with the open range set so the closure test stays local.
    rw [mem_closure_iff] at hs ⊢
    intro U hU hxU
    have hnonempty : (U ∩ t ∩ s).Nonempty := hs (U ∩ t) (hU.inter ht) ⟨hxU, hx⟩
    simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hnonempty
  · intro hs
    -- The localized set is smaller, so its closure still lies in the original closure.
    exact closure_mono (Set.inter_subset_left) hs

/-- a finite `EReal` height lies in the closure of the full `EReal`
epigraph exactly when the corresponding real height lies in the closure of the ordinary real
epigraph. -/
private lemma realHeight_mem_saddleClosure_iff_realEpigraphClosure
    {m : ℕ} (φ : (Fin m → ℝ) → EReal) (x : Fin m → ℝ) (r : ℝ) :
    ((x, (r : EReal)) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}) ↔
      ((x, r) ∈ closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ)) := by
  let ι : ((Fin m → ℝ) × ℝ) → ((Fin m → ℝ) × EReal) := fun p => (p.1, (p.2 : EReal))
  have hMap : ι = Prod.map id (fun r : ℝ => (r : EReal)) := by
    funext p
    cases p
    rfl
  have hEmb : Topology.IsEmbedding ι := by
    -- The real-height embedding is the identity on the horizontal coordinate and `ℝ ↪ EReal`
    -- on the vertical coordinate.
    rw [hMap]
    exact Topology.IsEmbedding.id.prodMap EReal.isEmbedding_coe
  have hOpenEmb : Topology.IsOpenEmbedding ι := by
    -- The same product map is an open embedding because the `EReal` coercion is open.
    rw [hMap]
    exact Topology.IsOpenEmbedding.id.prodMap EReal.isOpenEmbedding_coe
  have hOpenRange : IsOpen (Set.range ι) := by
    -- Finite-height points form an open range in the ambient `EReal` epigraph space.
    simpa using hOpenEmb.isOpen_range
  have hRange : (x, (r : EReal)) ∈ Set.range ι := ⟨(x, r), rfl⟩
  have himage :
      ι '' epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ =
        {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} ∩ Set.range ι := by
    -- Inside the finite-height range, the full `EReal` epigraph is exactly the image
    -- of the real epigraph.
    ext p
    rcases p with ⟨y, μ⟩
    constructor
    · rintro ⟨⟨z, s⟩, hp, hEq⟩
      have hEq' : (z, (s : EReal)) = (y, μ) := by
        simpa [ι] using hEq
      rcases Prod.mk.inj hEq' with ⟨hzy, hμs⟩
      refine ⟨?_, ?_⟩
      · simpa [hzy, hμs] using (mem_epigraph_univ_iff (f := φ)).1 hp
      · exact ⟨(z, s), by simpa [ι] using hEq⟩
    · rintro ⟨hp, ⟨⟨z, s⟩, hEq⟩⟩
      have hEq' : (z, (s : EReal)) = (y, μ) := by
        simpa [ι] using hEq
      rcases Prod.mk.inj hEq' with ⟨hzy, hμs⟩
      refine ⟨(z, s), ?_, hEq⟩
      · exact (mem_epigraph_univ_iff (f := φ)).2 (by simpa [hzy, hμs] using hp)
  have hRangeRestriction :
      (x, (r : EReal)) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} ↔
        (x, (r : EReal)) ∈
          closure ({p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} ∩ Set.range ι) :=
    mem_closure_inter_open_iff
      (α := (Fin m → ℝ) × EReal)
      (s := {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2})
      (t := Set.range ι) (x := (x, (r : EReal))) hRange hOpenRange
  have hEmbedClosure :
      ι (x, r) ∈ closure (ι '' epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) ↔
        (x, r) ∈ closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) := by
    have hclosure :
        closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) =
          ι ⁻¹' closure (ι '' epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) := by
      -- Open embeddings transport closure by preimage.
      simpa [ι] using
        hEmb.closure_eq_preimage_closure_image
          (s := epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ)
    simpa [hclosure]
  have hEmbedClosure' :
      (x, (r : EReal)) ∈ closure (ι '' epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) ↔
        (x, r) ∈ closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) := by
    simpa [ι] using hEmbedClosure
  have hEmbedClosure'' :
      (x, (r : EReal)) ∈
          closure ({p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} ∩ Set.range ι) ↔
        (x, r) ∈ closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ) := by
    simpa [himage] using hEmbedClosure'
  -- After restricting to the finite-height range, the two closure conditions are identical.
  exact hRangeRestriction.trans hEmbedClosure''

/-- the closure of the full `EReal` epigraph remains upward closed in the
second coordinate. -/
private lemma saddleClosure_upwardInSecondCoordinate
    {m : ℕ} {φ : (Fin m → ℝ) → EReal}
    {x : Fin m → ℝ} {μ ν : EReal}
    (hμν : μ ≤ ν)
    (hx : (x, μ) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}) :
    (x, ν) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} := by
  let T : ((Fin m → ℝ) × EReal) → ((Fin m → ℝ) × EReal) := fun p => (p.1, max p.2 ν)
  have hcont : Continuous T := by
    -- The map that raises the second coordinate to at least `ν` is continuous.
    have hsnd : Continuous (fun p : (Fin m → ℝ) × EReal => max p.2 ν) := by
      simpa [max_def] using (continuous_snd.max continuous_const)
    exact continuous_fst.prodMk hsnd
  have himage :
      T '' {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} ⊆
        {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} := by
    -- Raising the height preserves epigraph membership.
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩
    exact le_trans (by simpa using hq) (le_max_left _ _)
  have hximage :
      T (x, μ) ∈ closure (T '' {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}) := by
    -- Continuity sends closure points to closure points of the image.
    have hsubset :=
      image_closure_subset_closure_image (f := T)
        (s := {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}) hcont
    exact hsubset ⟨(x, μ), hx, rfl⟩
  have hclosure :
      closure (T '' {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}) ⊆
        closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} :=
    closure_mono himage
  have hT : T (x, μ) = (x, ν) := by
    simp [T, max_eq_right hμν]
  -- Apply the height-raising map at the specific closure point `(x, μ)`.
  exact hclosure (by simpa [hT] using hximage)

/-- the `EReal` epigraph hull used for saddle kernels is exactly the
Chapter 2 vertical-slice infimum `epigraphClosureInf`. -/
theorem extendedEpigraphEnvelope_eq_epigraphClosureInf
    {m : ℕ} (φ : (Fin m → ℝ) → EReal) :
    extendedEpigraphEnvelope φ = epigraphClosureInf φ := by
  funext x
  let A : Set EReal :=
    {μ : EReal | (x, μ) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}}
  let C : Set EReal :=
    {μ : EReal |
      ∃ r : ℝ, μ = (r : EReal) ∧
        (x, r) ∈ closure (epigraph (S := (Set.univ : Set (Fin m → ℝ))) φ)}
  have hC_to_A : C ⊆ A := by
    intro μ hμ
    rcases hμ with ⟨r, rfl, hr⟩
    -- Every finite-height real-epigraph witness is also a witness in the ambient `EReal` closure.
    simpa [A] using
      (realHeight_mem_saddleClosure_iff_realEpigraphClosure
        (φ := φ) (x := x) (r := r)).2 hr
  have hA_nonempty : A.Nonempty := by
    -- The top height always lies in the epigraph, hence also in its closure.
    refine ⟨⊤, ?_⟩
    show (x, (⊤ : EReal)) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2}
    apply subset_closure
    simp
  have hsInfA_le_sInfC : sInf A ≤ sInf C := by
    by_cases hC_nonempty : C.Nonempty
    · -- The full-epigraph infimum is below every finite-height witness.
      exact le_csInf hC_nonempty (fun μ hμ => sInf_le (hC_to_A hμ))
    · have hC_empty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC_nonempty
      simp [hC_empty]
  have hsInfC_le_sInfA : sInf C ≤ sInf A := by
    refine le_csInf hA_nonempty ?_
    intro μ hμ
    rcases (EReal.exists (p := fun z : EReal => z = μ)).1 ⟨μ, rfl⟩ with
      hμbot | hμtop | hμreal
    · -- If the ambient closure contains height `⊥`, upward closure forces every real height into
      -- the real epigraph closure, so the slice infimum is also `⊥`.
      have hAllReal : ∀ r : ℝ, ((r : EReal) ∈ C) := by
        intro r
        refine ⟨r, rfl, ?_⟩
        have hfull :
            (x, (r : EReal)) ∈ closure {p : (Fin m → ℝ) × EReal | φ p.1 ≤ p.2} :=
          saddleClosure_upwardInSecondCoordinate
            (φ := φ) (x := x) (μ := ⊥) (ν := (r : EReal)) bot_le
            (by simpa [A, eq_comm] using hμbot ▸ hμ)
        exact
          (realHeight_mem_saddleClosure_iff_realEpigraphClosure
            (φ := φ) (x := x) (r := r)).1 hfull
      have hbot : sInf C = (⊥ : EReal) := by
        have hle_all : ∀ r : ℝ, sInf C ≤ (r : EReal) := by
          intro r
          exact sInf_le (hAllReal r)
        rcases (EReal.exists (p := fun z : EReal => z = sInf C)).1 ⟨sInf C, rfl⟩ with
          hsBot | hsTop | hsReal
        · simpa [eq_comm] using hsBot
        · exfalso
          have : ¬ ((⊤ : EReal) ≤ (0 : EReal)) := by simp
          exact this (hsTop.symm ▸ hle_all 0)
        · rcases hsReal with ⟨a, ha⟩
          have : ¬ ((a : EReal) ≤ ((a - 1 : ℝ) : EReal)) := by
            apply not_le_of_gt
            exact_mod_cast (show a - 1 < a by linarith)
          exact (this (ha.symm ▸ hle_all (a - 1))).elim
      simpa [hbot, eq_comm] using hμbot
    · simpa [hμtop] using (show sInf C ≤ (⊤ : EReal) from le_top)
    · rcases hμreal with ⟨r, hμr⟩
      have hr : (r : EReal) ∈ C := by
        refine ⟨r, rfl, ?_⟩
        exact
          (realHeight_mem_saddleClosure_iff_realEpigraphClosure
            (φ := φ) (x := x) (r := r)).1
            (by simpa [A, hμr] using hμ)
      have hle : sInf C ≤ (r : EReal) := sInf_le hr
      simpa [hμr] using hle
  have hEqSetInf : sInf A = sInf C := le_antisymm hsInfA_le_sInfC hsInfC_le_sInfA
  calc
    extendedEpigraphEnvelope φ x = sInf A := by
      rfl
    _ = sInf C := hEqSetInf
    _ = epigraphClosureInf φ x := by
      -- `kCl_eq_epigraphClosureInf` is exactly the Chapter 2 identification of the finite-height
      -- slice infimum with `epigraphClosureInf`.
      simpa [C] using congrFun (kCl_eq_epigraphClosureInf (n := m) (k := φ)) x

/-- the closure-by-epigraph construction `epigraphClosureInf` is exactly
the ordinary lower semicontinuous hull. -/

theorem epigraphClosureInf_eq_envelope {m : ℕ} (f : (Fin m → ℝ) → EReal) :
    epigraphClosureInf f = ERealFunction.lowerSemicontinuousEnvelope f := by
  funext x
  unfold epigraphClosureInf
  rw [epigraph_univ_eq_realEpigraph, ← ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi]
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, hr, hlt⟩ := EReal.exists_between_coe_real h
    have hmem : (x, r) ∈ realEpigraph (ERealFunction.lowerSemicontinuousEnvelope f) :=
      mem_realEpigraph.mpr hr.le
    have hbound :
        sInf ((fun μ : ℝ => (μ : EReal)) ''
          {μ : ℝ | (x, μ) ∈ realEpigraph (ERealFunction.lowerSemicontinuousEnvelope f)}) ≤
          (r : EReal) :=
      sInf_le ⟨r, hmem, rfl⟩
    exact (not_lt_of_ge hbound) hlt
  · apply le_sInf
    rintro _ ⟨r, hr, rfl⟩
    exact mem_realEpigraph.mp hr

/-- when the directional-derivative function never takes the value `⊥`,
its epigraph hull agrees with the Chapter 2 convex closure. -/
private lemma epigraphClosureInf_eq_convexFunctionClosure_of_no_bot
    {m : ℕ} {D : (Fin m → ℝ) → EReal}
    (hnotbot : ∀ y : Fin m → ℝ, D y ≠ (⊥ : EReal)) :
    epigraphClosureInf D = convexFunctionClosure D := by
  -- In the no-`⊥` branch, `convexFunctionClosure` is literally the lower semicontinuous hull.
  calc
    epigraphClosureInf D = lowerSemicontinuousHull D :=
      (epigraphClosureInf_eq_envelope D).trans (lowerSemicontinuousHull_eq_envelope D).symm
    _ = convexFunctionClosure D := by
      symm
      simp [convexFunctionClosure, hnotbot]

/-- if a nonempty subdifferential identifies the ordinary epigraph hull with its support. -/
theorem epigraphClosure_directional_eq_support_of_nonempty
    {m : ℕ} {g : (Fin m → ℝ) → EReal} {x : Fin m → ℝ}
    (hg : ConvexFunction g)
    (hx : g x ≠ (⊤ : EReal) ∧ g x ≠ (⊥ : EReal))
    (hsub : Set.Nonempty (subgradientInequalitySet g x)) :
    epigraphClosureInf (upperDirectionalDerivativeAt g x) = subdifferentialSupportAt g x := by
  let D : (Fin m → ℝ) → EReal := upperDirectionalDerivativeAt g x
  have hclosureEq : convexFunctionClosure D = subdifferentialSupportAt g x := by
    -- Theorem 23.2 identifies the closure of the slice directional derivative with the slice
    -- support function.
    simpa [D] using
      (ERealConvex.directional_subdiff_spec
        g hg x hx (0 : Module.Dual ℝ (Fin m → ℝ))).2.2.2
  rcases hsub with ⟨xStar, hxStar⟩
  have hDnotbot : ∀ y : Fin m → ℝ, D y ≠ (⊥ : EReal) := by
    intro y hybot
    -- Any concrete subgradient gives a real lower bound, so the directional derivative cannot be
    -- `⊥` at that direction.
    have hminorant :
        ((xStar y : ℝ) : EReal) ≤ D y :=
      (((ERealConvex.directional_subdiff_spec
        g hg x hx xStar).1).1 hxStar) y
    have hcoeBot : ((xStar y : ℝ) : EReal) = (⊥ : EReal) := by
      have hminorantBot : ((xStar y : ℝ) : EReal) ≤ (⊥ : EReal) := by
        simpa [hybot] using hminorant
      exact le_antisymm hminorantBot bot_le
    exact (EReal.coe_ne_bot (xStar y)) hcoeBot
  calc
    epigraphClosureInf D = convexFunctionClosure D :=
      epigraphClosureInf_eq_convexFunctionClosure_of_no_bot
        (D := D) hDnotbot
    _ = subdifferentialSupportAt g x := hclosureEq

/-- A first supporting slope exists exactly when the reflected slice has a supporting slope. -/
theorem firstSupergradients_nonempty_iff
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ} :
    Set.Nonempty (firstSupergradients K u v) ↔
      Set.Nonempty (subgradientInequalitySet (fun x => -K (-x) v) (-u)) := by
  constructor
  · rintro ⟨uStar, huStar⟩
    refine ⟨dotProductEquiv ℝ (Fin m) uStar, ?_⟩
    -- Rewrite the textbook set membership through the preimage description of the slice
    -- subdifferential.
    have hpre :
        uStar ∈
          ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (fun x => -K (-x) v) (-u)) := by
      simpa [subgradient_eq_firstSupergradients (K := K) (u := u)
        (v := v)] using huStar
    simpa using hpre
  · rintro ⟨xStar, hxStar⟩
    refine ⟨(dotProductEquiv ℝ (Fin m)).symm xStar, ?_⟩
    -- Pull the Euclidean subgradient back through the dot-product equivalence.
    have hpre :
        (dotProductEquiv ℝ (Fin m)).symm xStar ∈
          ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (fun x => -K (-x) v) (-u)) := by
      simpa using hxStar
    simpa [subgradient_eq_firstSupergradients (K := K) (u := u)
      (v := v)] using hpre

/-- The convex closure of the reflected directional derivative equals the first-slice support. -/
theorem convexClosure_reflectedDerivative_eq_support
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : (∀ b, ConvexFunction (fun a => -K a b)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal)) :
    convexFunctionClosure (reflectedDirectionalDerivative K u v) =
      SupportFunction.coordinate (firstSupergradients K u v) := by
  let g : (Fin m → ℝ) → EReal := fun x => -K (-x) v
  have hg : ConvexFunction g := by
    -- Reuse the dedicated reflected-slice convexity helper from the main textbook route.
    simpa [g] using convex_reflectedFirstSlice (K := K) hSaddle v
  have hgu : g (-u) ≠ (⊤ : EReal) ∧ g (-u) ≠ (⊥ : EReal) := by
    -- Recentring preserves the finite base value via the reflected-base helper.
    simpa [g] using
      finite_reflectedFirstSlice (K := K) (u := u) (v := v) hFinite
  have hphiEq :
      reflectedDirectionalDerivative K u v =
        upperDirectionalDerivativeAt g (-u) := by
    -- The whole directional-derivative function is already identified by the recentering helper.
    simpa [g] using
      reflectedDerivative_eq_sliceDerivative
        (K := K) hSaddle (u := u) (v := v) hFinite
  calc
    convexFunctionClosure (reflectedDirectionalDerivative K u v) =
        convexFunctionClosure (upperDirectionalDerivativeAt g (-u)) := by
      rw [hphiEq]
    _ = subdifferentialSupportAt g (-u) := by
      -- This is the precise closure/support identity provided by Theorem 23.2.
      simpa using
        (ERealConvex.directional_subdiff_spec
          g hg (-u) hgu (0 : Module.Dual ℝ (Fin m → ℝ))).2.2.2
    _ = SupportFunction.coordinate (firstSupergradients K u v) := by
      -- Translate the reflected-slice support back to textbook first-partial coordinates.
      simpa [g] using
        reflectedSupport_eq_firstSupport
          (K := K) (u := u) (v := v)

/-- the textbook hull/support identity is correct on the honest branch
where the first partial subdifferential is nonempty. -/
theorem extendedEpigraphEnvelope_eq_support_of_nonempty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : (∀ b, ConvexFunction (fun a => -K a b)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartial : Set.Nonempty (firstSupergradients K u v)) :
    extendedEpigraphEnvelope (reflectedDirectionalDerivative K u v) =
      SupportFunction.coordinate (firstSupergradients K u v) := by
  let g : (Fin m → ℝ) → EReal := fun x => -K (-x) v
  have hg : ConvexFunction g := by
    -- Reuse the same reflected-slice convexity helper used in the closure computation.
    simpa [g] using convex_reflectedFirstSlice (K := K) hSaddle v
  have hgu : g (-u) ≠ (⊤ : EReal) ∧ g (-u) ≠ (⊥ : EReal) := by
    -- Recentring preserves the finiteness of the base value via the same dedicated helper.
    simpa [g] using
      finite_reflectedFirstSlice (K := K) (u := u) (v := v) hFinite
  let D : (Fin m → ℝ) → EReal := upperDirectionalDerivativeAt g (-u)
  have hphiEq :
      reflectedDirectionalDerivative K u v = D := by
    -- The reflected-slice equality now comes from the whole-function recentering helper.
    simpa [D, g] using
      reflectedDerivative_eq_sliceDerivative
        (K := K) hSaddle (u := u) (v := v) hFinite
  have hsliceNonempty : Set.Nonempty (subgradientInequalitySet g (-u)) :=
    (firstSupergradients_nonempty_iff
      (K := K) (u := u) (v := v)).1 hpartial
  calc
    extendedEpigraphEnvelope (reflectedDirectionalDerivative K u v) =
        epigraphClosureInf D := by
      rw [hphiEq]
      rw [extendedEpigraphEnvelope_eq_epigraphClosureInf (φ := D)]
    _ = subdifferentialSupportAt g (-u) := by
      -- On the nonempty branch, Chapter 23 and Chapter 2 agree on the directional-derivative
      -- hull.
      exact
        epigraphClosure_directional_eq_support_of_nonempty
          (g := g) (x := -u) hg hgu hsliceNonempty
    _ = SupportFunction.coordinate (firstSupergradients K u v) := by
      -- Translate the slice support back to the textbook first partial subdifferential.
      simpa [g] using
        reflectedSupport_eq_firstSupport
          (K := K) (u := u) (v := v)

/-- Let `K` be a saddle function on `ℝ^m × ℝ^n`, and let `(u, v)` be a point with
finite value `K u v`. Define `φ(u') = -K'(u, v; -u', 0)`. Then `φ` is a convex function on
`ℝ^m`, and the convex closure of `φ` coincides with the support function of the closed
convex set `∂₁ K(u, v)`. -/
theorem convex_reflectedDerivative_and_support
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : (∀ b, ConvexFunction (fun a => -K a b)))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal)) :
    ConvexFunction (reflectedDirectionalDerivative K u v) ∧
      ∀ u' : Fin m → ℝ,
        convexFunctionClosure (reflectedDirectionalDerivative K u v) u' =
          SupportFunction.coordinate (firstSupergradients K u v) u' := by
  let g : (Fin m → ℝ) → EReal := fun x => -K (-x) v
  have hg : ConvexFunction g := by
    -- Reuse the reflected-slice convexity helper so the theorem follows the textbook route
    -- without re-deriving the slice geometry.
    simpa [g] using convex_reflectedFirstSlice (K := K) hSaddle v
  have hgu : g (-u) ≠ (⊤ : EReal) ∧ g (-u) ≠ (⊥ : EReal) := by
    -- At the reflected base point the slice still has the finite value `-K u v`.
    simpa [g] using
      finite_reflectedFirstSlice (K := K) (u := u) (v := v) hFinite
  have hphiEq :
      reflectedDirectionalDerivative K u v =
        upperDirectionalDerivativeAt g (-u) := by
    -- The textbook `φ` is exactly the Chapter 23 directional derivative of the recentered slice.
    simpa [g] using
      reflectedDerivative_eq_sliceDerivative
        (K := K) hSaddle (u := u) (v := v) hFinite
  have hphiConv : ConvexFunction (reflectedDirectionalDerivative K u v) := by
    -- Directional derivatives of convex functions are convex, and `φ` is one of those.
    have hdirConv : ConvexFunction (upperDirectionalDerivativeAt g (-u)) :=
      (convex_directionalDerivative_monotone_exists_and_sublinear g hg (-u) hgu).2.2.1
    simpa [hphiEq] using hdirConv
  refine ⟨hphiConv, ?_⟩
  intro u'
  -- Rewrite the local hull directly to the textbook support function.
  calc
    convexFunctionClosure (reflectedDirectionalDerivative K u v) u' =
        SupportFunction.coordinate (firstSupergradients K u v) u' := by
      rw [convexClosure_reflectedDerivative_eq_support
        (K := K) hSaddle (u := u) (v := v) hFinite]

end Bifunction
