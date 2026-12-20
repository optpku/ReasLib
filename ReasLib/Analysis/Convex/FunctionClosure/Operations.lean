/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen, Weiran Shi, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function.Pointwise
public import ReasLib.Analysis.Convex.RecessionFunction.Pointwise
public import ReasLib.Analysis.Convex.EpigraphInterior
import ReasLib.Analysis.Convex.FunctionClosure.Segment
import ReasLib.Analysis.Convex.FunctionClosure.EuclideanEpigraph
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Order.FiniteFamily

/-!
# Convex closure of sums and suprema

A finite sum of proper convex functions has the expected relative-interior
formula for its effective domain when the component domains share a
relative-interior point. Under that qualification, convex closure commutes with
the sum. Closure also commutes with a pointwise supremum that is finite at a
common relative-interior point. For a nonempty finite family, equality of the
effective-domain closures supplies this qualification.

For closed proper functions, a finite value of the sum or supremum ensures
that the resulting function is closed and proper, and its recession function
is the sum or supremum of the component recession functions, respectively.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 9 and 16.
-/

public section

noncomputable section

open scoped BigOperators Topology

/-- If the effective domains of a finite family of proper convex functions have a common
relative-interior point, the relative interior of the effective domain of their sum is the
intersection of the relative interiors of the component domains. -/
lemma ri_effectiveDomain_sum_eq_iInter
    {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let fSum : (Fin n → Real) → EReal := fun x => Finset.univ.sum (fun i => f i x)
    (⋂ i,
        euclideanRelativeInterior n
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))).Nonempty →
    euclideanRelativeInterior n
        (Set.image e.symm (effectiveDomain (Set.univ : Set (Fin n → Real)) fSum)) =
      ⋂ i,
        euclideanRelativeInterior n
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))) := by
  classical
  intro e fSum hri
  have hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal) := by
    intro i x
    exact (hproper i).2.2 _ (by simp)
  have effectiveDomain_univ_eq (g : (Fin n → Real) → EReal) :
      effectiveDomain Set.univ g = effective_domain g := by
    ext x
    simp [effectiveDomain_eq, effective_domain]
  have hdom :
      effectiveDomain (Set.univ : Set (Fin n → Real)) fSum =
        ⋂ i, effectiveDomain (Set.univ : Set (Fin n → Real)) (f i) :=
    by simpa only [fSum, effectiveDomain_univ_eq] using
      effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot f hnotbot
  have hconv_i :
      ∀ i,
        Convex Real
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))) := by
    intro i
    have hconv_dom :
        Convex Real (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f i) (hproper i).1
    simpa using hconv_dom.linear_image (e.symm.toLinearMap)
  have himage :
      Set.image e.symm (effectiveDomain (Set.univ : Set (Fin n → Real)) fSum) =
        ⋂ i, Set.image e.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) := by
    calc
      Set.image e.symm (effectiveDomain (Set.univ : Set (Fin n → Real)) fSum) =
          Set.image e.symm (⋂ i, effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) := by
        simp [hdom]
      _ = ⋂ i, Set.image e.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) := by
        simpa using
          (Set.image_iInter (f := e.symm)
            (s := fun i => effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))
            (hf := e.symm.toLinearEquiv.bijective))
  calc
    euclideanRelativeInterior n
        (Set.image e.symm (effectiveDomain (Set.univ : Set (Fin n → Real)) fSum)) =
        euclideanRelativeInterior n
          (⋂ i, Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))) := by
      simp [himage]
    _ = ⋂ i,
        euclideanRelativeInterior n
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))) := by
      simpa using
        (euclideanRelativeInterior_iInter_eq_iInter_relativeInterior_of_finite n
          (C := fun i =>
            Set.image e.symm
              (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))
          (hC := hconv_i) (hri := hri))

/-- If the effective domains of a finite family of proper convex functions have a common
relative-interior point, the closure of their sum is the sum of their closures. -/
lemma convexFunctionClosure_sum_eq_sum_closure
    {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let fSum : (Fin n → Real) → EReal := fun x => Finset.univ.sum (fun i => f i x)
    (∃ x : EuclideanSpace Real (Fin n),
      ∀ i : Fin m,
        x ∈
          euclideanRelativeInterior n
            (Set.image e.symm
              (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))) →
    convexFunctionClosure fSum =
      fun x => Finset.univ.sum (fun i => convexFunctionClosure (f i) x) := by
  classical
  intro e fSum hri
  rcases hri with ⟨x0, hx0⟩
  have hx0_inter :
      x0 ∈ ⋂ i,
        euclideanRelativeInterior n
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))) := by
    refine Set.mem_iInter.2 ?_
    intro i
    exact hx0 i
  have hri_nonempty :
      (⋂ i,
          euclideanRelativeInterior n
            (Set.image e.symm
              (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))).Nonempty :=
    ⟨x0, hx0_inter⟩
  have hri_eq :
      euclideanRelativeInterior n
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) fSum)) =
        ⋂ i,
          euclideanRelativeInterior n
            (Set.image e.symm
              (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i))) :=
    by
      simpa [e, fSum] using
        (ri_effectiveDomain_sum_eq_iInter (f := f) hproper) hri_nonempty
  have hx0_sum :
      x0 ∈
        euclideanRelativeInterior n
          (Set.image e.symm
            (effectiveDomain (Set.univ : Set (Fin n → Real)) fSum)) := by
    simpa [hri_eq] using hx0_inter
  have hx0_dom :
      ∀ i : Fin m, e x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (f i) := by
    intro i
    have hx0_mem :
        x0 ∈ Set.image e.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) :=
      (euclideanRelativeInterior_subset_closure n
        (Set.image e.symm
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))).1 (hx0 i)
    rcases hx0_mem with ⟨y, hy, rfl⟩
    simpa using hy
  have hnot_top_term : ∀ i : Fin m, f i (e x0) ≠ (⊤ : EReal) := by
    intro i
    exact mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → Real))) (f := f i) (x := e x0) (hx0_dom i)
  have hnot_top_sum :
      fSum (e x0) ≠ (⊤ : EReal) := by
    have hsum_ne_top :
        Finset.univ.sum (fun i => f i (e x0)) ≠ (⊤ : EReal) := by
      exact EReal.finset_sum_ne_top Finset.univ (fun i => f i (e x0))
        (fun i _ => hnot_top_term i)
    simpa [fSum] using hsum_ne_top
  have hproper_sum :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fSum := by
    have hexists : ∃ x : Fin n → Real, fSum x ≠ (⊤ : EReal) := ⟨e x0, hnot_top_sum⟩
    simpa [fSum] using
      (properConvexFunctionOn_sum_of_exists_ne_top (f := f) hproper hexists)
  funext y
  let yE : EuclideanSpace Real (Fin n) := e.symm y
  have hx0_sum' :
      x0 ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) fSum) := by
    simpa [ContinuousLinearEquiv.image_symm_eq_preimage] using! hx0_sum
  have hlim_sum :
      Filter.Tendsto
          (fun t : Real => fSum ((1 - t) • x0 + t • yE))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
          (𝓝 (convexFunctionClosure fSum y)) :=
    by
      have hlim :=
        (convexFunctionClosure_eq_limit_along_segment (f := fSum) (x := x0) hx0_sum').1
          hproper_sum yE
      simpa [yE, e] using hlim
  have hlim_i :
      ∀ i : Fin m,
        Filter.Tendsto
            (fun t : Real => f i ((1 - t) • x0 + t • yE))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
            (𝓝 (convexFunctionClosure (f i) y)) := by
    intro i
    have hx0_i :
        x0 ∈
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) := by
      simpa [ContinuousLinearEquiv.image_symm_eq_preimage] using! hx0 i
    have hlim :=
      (convexFunctionClosure_eq_limit_along_segment (f := f i) (x := x0) hx0_i).1
        (hproper i) yE
    simpa [yE, e] using hlim
  have hnotbot_closure :
      ∀ i : Fin m, convexFunctionClosure (f i) y ≠ (⊥ : EReal) := by
    intro i
    have hproper_cl :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
          (convexFunctionClosure (f i)) :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
        (f := f i) (hproper i)).1.2
    exact hproper_cl.2.2 y (by simp)
  have hnotbot_sum_closure :
      ∀ s : Finset (Fin m),
        s.sum (fun i => convexFunctionClosure (f i) y) ≠ (⊥ : EReal) := by
    intro s
    exact EReal.finset_sum_ne_bot s (fun i => convexFunctionClosure (f i) y)
      (fun i _ => hnotbot_closure i)
  have hlim_sum' :
      Filter.Tendsto
          (fun t : Real =>
            Finset.univ.sum (fun i => f i ((1 - t) • x0 + t • yE)))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
          (𝓝 (Finset.univ.sum (fun i => convexFunctionClosure (f i) y))) := by
    classical
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin m))) ?_ ?_
    · simp
    · intro a s ha hs
      have hcont :
          ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
            (convexFunctionClosure (f a) y,
              s.sum (fun i => convexFunctionClosure (f i) y)) := by
        have hnotbot_a : convexFunctionClosure (f a) y ≠ (⊥ : EReal) := hnotbot_closure a
        have hnotbot_s :
            s.sum (fun i => convexFunctionClosure (f i) y) ≠ (⊥ : EReal) :=
          hnotbot_sum_closure s
        exact EReal.continuousAt_add (h := Or.inr hnotbot_s) (h' := Or.inl hnotbot_a)
      have hpair :
          Filter.Tendsto
              (fun t : Real =>
                (f a ((1 - t) • x0 + t • yE),
                  s.sum (fun i => f i ((1 - t) • x0 + t • yE))))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
              (𝓝 (convexFunctionClosure (f a) y,
                s.sum (fun i => convexFunctionClosure (f i) y))) := by
        simpa [nhds_prod_eq] using (hlim_i a).prodMk hs
      have hsum :
          Filter.Tendsto
              (fun t : Real =>
                f a ((1 - t) • x0 + t • yE) +
                  s.sum (fun i => f i ((1 - t) • x0 + t • yE)))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
              (𝓝 (convexFunctionClosure (f a) y +
                s.sum (fun i => convexFunctionClosure (f i) y))) :=
        by
          simpa [Function.comp] using! hcont.tendsto.comp hpair
      simpa [Finset.sum_insert, ha] using hsum
  have hEq :
      convexFunctionClosure fSum y =
        Finset.univ.sum (fun i => convexFunctionClosure (f i) y) :=
    tendsto_nhds_unique hlim_sum (by simpa [fSum] using hlim_sum')
  exact hEq

/-- At a point in the relative interior of every component effective domain where the pointwise
supremum is finite, the point at height one above that supremum belongs to every relative
interior of the component epigraphs. -/
lemma mem_iInter_riEpigraph_of_common_ri_dom
    {n : Nat} {I : Type _} {f : I → (Fin n → Real) → EReal}
    (hconv : ∀ i : I, ConvexFunction (f i)) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let fSup : (Fin n → Real) → EReal := fun x => iSup (fun i => f i x)
    ∀ {x0 : EuclideanSpace Real (Fin n)},
      (∀ i : I,
        x0 ∈
          euclideanRelativeInterior n
            (Set.image e.symm
              (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))) →
      fSup (e.symm x0) ≠ (⊤ : EReal) →
      fSup (e.symm x0) ≠ (⊥ : EReal) →
      (appendAffineEquiv n 1
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0),
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => (fSup (e.symm x0)).toReal + 1)))
        ∈ ⋂ i, riEpigraph (f i) := by
  classical
  intro e fSup x0 hx0 htop hbot
  have htop' : fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) ≠ (⊤ : EReal) := by
    simpa using! htop
  have hbot' : fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) ≠ (⊥ : EReal) := by
    simpa using! hbot
  set μ : Real := (fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0)).toReal + 1
  have hle_sup :
      fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) ≤
        (fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0)).toReal := by
    exact le_of_eq (EReal.coe_toReal htop' hbot').symm
  have hlt_real :
      (fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0)).toReal < μ := by
    simp [μ]
  have hlt_coe :
      ((fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0)).toReal : EReal) <
        (μ : EReal) := by
    exact (EReal.coe_lt_coe_iff).2 hlt_real
  have hlt_sup :
      fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) < (μ : EReal) :=
    lt_of_le_of_lt hle_sup hlt_coe
  have hx0_pre :
      ∀ i : I,
        x0 ∈
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) := by
    intro i
    simpa [ContinuousLinearEquiv.image_symm_eq_preimage] using! hx0 i
  have hmem_i :
      ∀ i : I,
        (appendAffineEquiv n 1
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
                ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0),
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => μ))) ∈ riEpigraph (f i) := by
    intro i
    have hxri :
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) ∈
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)) := by
      simpa using (hx0_pre i)
    have hle_i :
        f i ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) ≤
          fSup ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) :=
      le_iSup (fun j => f j ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0)) i
    have hlt_i :
        f i ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) < (μ : EReal) :=
      lt_of_le_of_lt hle_i hlt_sup
    exact
      (riEpigraph_mem_iff (n := n) (f := f i) (hconv i)
        (x := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) x0) (μ := μ)).2
        ⟨hxri, hlt_i, EReal.coe_lt_top μ⟩
  exact Set.mem_iInter.2 hmem_i

private theorem euclideanEpigraph_iSup {n : Nat} {I : Type*}
    (f : I → (Fin n → Real) → EReal) :
    euclideanEpigraph (fun x => ⨆ i, f i x) = ⋂ i, euclideanEpigraph (f i) := by
  ext w
  obtain ⟨⟨y, z⟩, rfl⟩ := (appendAffineEquiv n 1).surjective w
  let coords := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)
  let μ := coords z 0
  have hz : coords.symm (fun _ => μ) = z := by
    apply coords.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  let x := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n) y
  have hy : (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x = y :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm_apply_apply y
  rw [← hy, ← hz, Set.mem_iInter, mem_euclidean_epigraph_iff]
  simpa only [coords, mem_euclidean_epigraph_iff] using
    (iSup_le_iff : (⨆ i, f i x) ≤ (μ : EReal) ↔ ∀ i, f i x ≤ (μ : EReal))

/-- The closure of a pointwise supremum of proper convex functions is the supremum of their
closures if the supremum is finite at a common relative-interior point of their effective
domains. -/
theorem convexFunctionClosure_iSup_eq_iSup_closure
    {n : Nat} {I : Type _} {f : I → (Fin n → Real) → EReal}
    (hproper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let fSup : (Fin n → Real) → EReal := fun x => iSup (fun i => f i x)
    (∃ x : EuclideanSpace Real (Fin n),
        (∀ i : I,
          x ∈
            euclideanRelativeInterior n
              (Set.image e.symm
                (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))) ∧
        fSup (e.symm x) ≠ (⊤ : EReal) ∧ fSup (e.symm x) ≠ (⊥ : EReal)) →
      convexFunctionClosure fSup =
        fun x => iSup (fun i => convexFunctionClosure (f i) x) := by
  classical
  intro e fSup hri
  rcases hri with ⟨x0, hx0, htop, hbot⟩
  have hproper_sup := properConvexFunctionOn_iSup_of_exists (f := f) hproper
    ⟨e.symm x0, htop, hbot⟩
  have hconv : ∀ i, ConvexFunction (f i) := fun i => (hproper i).1
  have hri_epi : (⋂ i, riEpigraph (f i)).Nonempty :=
    ⟨_, mem_iInter_riEpigraph_of_common_ri_dom hconv hx0 htop hbot⟩
  let g : (Fin n → Real) → EReal := fun x => ⨆ i, convexFunctionClosure (f i) x
  have hclosed_g : ERealFunction.ClosedConvexFunction g :=
    closedConvexFunction_iSup_of_closed (fun i =>
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (hproper i)).1.1)
  have hcl : closure (euclideanEpigraph fSup) = euclideanEpigraph g := by
    change closure (euclideanEpigraph (fun x => ⨆ i, f i x)) =
      euclideanEpigraph (fun x => ⨆ i, convexFunctionClosure (f i) x)
    rw [euclideanEpigraph_iSup, euclideanEpigraph_iSup
      (fun i => convexFunctionClosure (f i))]
    rw [euclidean_closure_iInter_eq_iInter_closure_of_common_relativeInterior (n + 1)
      (fun i => euclideanEpigraph (f i)) (fun i => convex_embedded_epigraph (hconv i)) hri_epi]
    exact Set.iInter_congr (fun i =>
      closure_embedded_epigraph_eq_convexFunctionClosure (fun x => (hproper i).2.2 x (by simp)))
  have hcl_product := closure_epigraph_eq_of_embedded_closure_eq (f := fSup) (g := g)
    (by simpa only [closure_closure] using congrArg closure hcl)
  have hbot_g : ∀ x, g x ≠ (⊥ : EReal) := by
    have hI : Nonempty I := by
      by_contra hI
      have hEmpty : IsEmpty I := not_nonempty_iff.mp hI
      apply hbot
      apply le_antisymm _ bot_le
      exact iSup_le (fun i => (hEmpty.false i).elim)
    obtain ⟨i⟩ := hI
    intro x
    have hproper_cl :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (hproper i)).1.2
    exact ne_of_gt ((properConvexFunctionOn_univ_imp_bot_lt hproper_cl x).trans_le
      (le_iSup (fun j => convexFunctionClosure (f j) x) i))
  exact (convexFunctionClosure_eq_of_epigraph_closure_eq
    (fun x => hproper_sup.2.2 x (by simp)) hbot_g hcl_product).trans
    (convexFunctionClosure_eq_of_closedConvexFunction hclosed_g hbot_g)

/-- For a finite family of proper convex functions, a finite sum value and closedness of
all summands imply that the sum is closed and proper and that its recession function is the
sum of the recession functions. A common relative-interior point of the effective domains
ensures that the closure of the sum is the sum of the closures. -/
theorem finSum_closedProper_recession_closure
    {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let fSum : (Fin n → Real) → EReal := fun x => Finset.univ.sum (fun i => f i x)
    ((∀ i : Fin m, ERealFunction.ClosedConvexFunction (f i)) →
        (∃ x : Fin n → Real, fSum x ≠ (⊤ : EReal)) →
        ERealFunction.ClosedConvexFunction fSum ∧
          ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fSum ∧
          recessionFunctionEReal fSum =
            fun y => Finset.univ.sum (fun i => recessionFunctionEReal (f i) y)) ∧
      ((∃ x : EuclideanSpace Real (Fin n),
          ∀ i : Fin m,
            x ∈
              euclideanRelativeInterior n
                (Set.image e.symm
                  (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))) →
        convexFunctionClosure fSum =
          fun x => Finset.univ.sum (fun i => convexFunctionClosure (f i) x)) := by
  intro e fSum
  refine ⟨fun hclosed hfinite => ⟨closedConvexFunction_sum_of_closed hclosed hproper,
    properConvexFunctionOn_sum_of_exists_ne_top hproper hfinite,
    recessionFunctionEReal_finSum hproper hclosed hfinite⟩, ?_⟩
  exact convexFunctionClosure_sum_eq_sum_closure hproper

/-- For a family of proper convex functions, a finite supremum value and closedness of all
members imply that the supremum is closed and proper and that its recession function is the
supremum of the recession functions. If the supremum is finite at a common relative-interior
point of the effective domains, its closure is the supremum of the closures. -/
theorem iSup_closedProper_recession_closure
    {n : Nat} {I : Type _} {f : I → (Fin n → Real) → EReal}
    (hproper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let fSup : (Fin n → Real) → EReal := fun x => iSup (fun i => f i x)
    ((∀ i : I, ERealFunction.ClosedConvexFunction (f i)) →
        (∃ x : Fin n → Real, fSup x ≠ (⊤ : EReal) ∧ fSup x ≠ (⊥ : EReal)) →
        ERealFunction.ClosedConvexFunction fSup ∧
          ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fSup ∧
          recessionFunctionEReal fSup =
            fun y => iSup (fun i => recessionFunctionEReal (f i) y)) ∧
      ((∃ x : EuclideanSpace Real (Fin n),
          (∀ i : I,
            x ∈
              euclideanRelativeInterior n
                (Set.image e.symm
                  (effectiveDomain (Set.univ : Set (Fin n → Real)) (f i)))) ∧
          fSup (e.symm x) ≠ (⊤ : EReal) ∧ fSup (e.symm x) ≠ (⊥ : EReal)) →
        convexFunctionClosure fSup =
          fun x => iSup (fun i => convexFunctionClosure (f i) x)) := by
  intro e fSup
  refine ⟨fun hclosed hfinite => ⟨closedConvexFunction_iSup_of_closed hclosed,
    properConvexFunctionOn_iSup_of_exists hproper hfinite,
    recessionFunctionEReal_iSup hproper hclosed hfinite⟩, ?_⟩
  exact convexFunctionClosure_iSup_eq_iSup_closure hproper

/-- A nonempty finite family of proper convex functions with a common effective-domain
closure has a common relative-interior point at which its supremum is below positive infinity. -/
theorem ERealConvex.exists_common_ri_of_common_domain_closure
    {n : ℕ} {ι : Type _} [Fintype ι] [Nonempty ι]
    (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) (C : Set (Fin n → ℝ))
    (hC : ∀ i, closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) = C) :
    ∃ x0 : EuclideanSpace ℝ (Fin n),
      (∀ i,
          x0 ∈
            euclideanRelativeInterior n
              (Set.image (EuclideanSpace.equiv (Fin n) ℝ).symm
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))) ∧
        (iSup (fun i => f i ((EuclideanSpace.equiv (Fin n) ℝ) x0))) ≠ (⊤ : EReal) := by
  classical
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  let e := (EuclideanSpace.equiv (Fin n) ℝ)
  let domE : ι → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i =>
      Set.image e.symm (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))
  let CE : Set (EuclideanSpace ℝ (Fin n)) := Set.image e.symm C
  have hconv_dom :
      ∀ i, Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) := by
    intro i
    exact
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f i) (hf i).1
  have hconv_domE : ∀ i, Convex ℝ (domE i) := by
    intro i
    exact (hconv_dom i).linear_image e.symm.toLinearMap
  have hne_dom :
      ∀ i, (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)).Nonempty := by
    intro i
    exact properConvexFunctionOn_effectiveDomain_nonempty (hf i)
  have hconv_C : Convex ℝ C := by
    have hconv0 :
        Convex ℝ (closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i0))) :=
      (hconv_dom i0).closure
    simpa [hC i0] using hconv0
  have hconv_CE : Convex ℝ CE := by
    exact hconv_C.linear_image e.symm.toLinearMap
  have hCne : C.Nonempty := by
    have hne0 :
        (closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i0))).Nonempty :=
      (hne_dom i0).closure
    simpa [hC i0] using hne0
  have hCEne : CE.Nonempty := by
    rcases hCne with ⟨x, hx⟩
    exact ⟨e.symm x, ⟨x, hx, rfl⟩⟩
  have hcl_domE : ∀ i, closure (domE i) = CE := by
    intro i
    have hcl :=
      (e.symm.toHomeomorph.image_closure
        (s := effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))).symm
    simpa [domE, CE, hC i] using hcl
  have hCE_closed : IsClosed CE := by
    have hcl0 : closure (domE i0) = CE := hcl_domE i0
    simpa [hcl0] using (isClosed_closure : IsClosed (closure (domE i0)))
  obtain ⟨x0, hx0C⟩ :
      (euclideanRelativeInterior n CE).Nonempty :=
    (euclideanRelativeInterior_closure_convex_affineSpan n CE hconv_CE).2.2.2.2 hCEne
  have hri_eq :
      ∀ i, euclideanRelativeInterior n (domE i) = euclideanRelativeInterior n CE := by
    intro i
    have hcl' : closure (domE i) = closure CE := by
      calc
        closure (domE i) = CE := hcl_domE i
        _ = closure CE := by simp
    exact euclideanRelativeInterior_eq_of_closure_eq n (domE i) CE (hconv_domE i) hconv_CE hcl'
  have hx0ri : ∀ i, x0 ∈ euclideanRelativeInterior n (domE i) := by
    intro i
    simpa [hri_eq i] using hx0C
  have hx0_dom :
      ∀ i, (e x0) ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := by
    intro i
    have hx0_mem : x0 ∈ domE i := (euclideanRelativeInterior_subset_closure n (domE i)).1 (hx0ri i)
    rcases hx0_mem with ⟨x', hx', hx0_eq⟩
    have hx_eq : x' = e x0 := by
      simpa using congrArg e hx0_eq
    simpa [hx_eq] using hx'
  have hlt_top : iSup (fun i => f i (e x0)) < (⊤ : EReal) := by
    let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hm : 0 < Fintype.card ι := by
      simpa using (Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι))
    have hlt' :
        iSup (fun k : Fin (Fintype.card ι) => f (eFin.symm k) (e x0)) < (⊤ : EReal) := by
      refine iSup_lt_of_forall_lt_fin (m := Fintype.card ι) (r := (⊤ : EReal)) hm ?_
      intro k
      have hx0_lt :
          f (eFin.symm k) (e x0) < (⊤ : EReal) := by
        have hx0' :
            (e x0) ∈ (Set.univ : Set (Fin n → ℝ)) ∧
              f (eFin.symm k) (e x0) < (⊤ : EReal) := by
          simpa [effectiveDomain_eq] using (hx0_dom (eFin.symm k))
        exact hx0'.2
      exact hx0_lt
    have hcongr :
        iSup (fun i : ι => f i (e x0)) =
          iSup (fun k : Fin (Fintype.card ι) => f (eFin.symm k) (e x0)) := by
      refine (Equiv.iSup_congr eFin ?_)
      intro i
      simp
    simpa [hcongr] using hlt'
  exact ⟨x0, hx0ri, ne_of_lt hlt_top⟩

/-- Convex-function closure commutes with the supremum of a nonempty finite family of
proper convex functions with the same effective-domain closure. -/
theorem ERealConvex.closure_iSup_eq_of_common_domain_closure
    {n : ℕ} {ι : Type _} [Fintype ι] [Nonempty ι]
    (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) (C : Set (Fin n → ℝ))
    (hC : ∀ i, closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) = C) :
    convexFunctionClosure (fun x => iSup (fun i => f i x)) =
      fun x => iSup (fun i => convexFunctionClosure (f i) x) := by
  obtain ⟨x0, hx0ri, hx0_top⟩ := ERealConvex.exists_common_ri_of_common_domain_closure f hf C hC
  let x := EuclideanSpace.equiv (Fin n) ℝ x0
  have hx0_bot : iSup (fun i => f i x) ≠ (⊥ : EReal) := by
    obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
    intro hbot
    have hle := le_iSup (fun i => f i x) i0
    rw [hbot] at hle
    exact (hf i0).2.2 x (Set.mem_univ x) (le_antisymm hle bot_le)
  exact convexFunctionClosure_iSup_eq_iSup_closure hf ⟨x0, hx0ri, hx0_top, hx0_bot⟩
