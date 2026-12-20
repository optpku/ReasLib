/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.FamilyClosure
import ReasLib.Analysis.Convex.FunctionClosure.Operations
import ReasLib.Analysis.Convex.Conjugate.DomainSupport
import ReasLib.Analysis.Convex.EpigraphHull.Recession

/-!
# Conjugates of pointwise suprema

For a family of proper convex functions on real coordinate space, the conjugate of
the pointwise supremum of their closures is the closed convex hull of the conjugates.
For a nonempty finite family whose effective domains have a common closure, the
conjugate of the original supremum equals the convex hull of the conjugates. Its
value at each dual point is attained by a weighted sum of conjugate values with
that point as barycenter.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

/-- The conjugate of the pointwise supremum of closures is the closed hull of the conjugates. -/
theorem conjugate_sSup_closures {n : ℕ} {ι : Sort _} (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    fenchelConjugate (fun x ↦ sSup (Set.range fun i ↦ convexFunctionClosure (f i) x)) =
      convexFunctionClosure (convexHullFunctionFamily fun i ↦ fenchelConjugate (f i)) := by
  rw [← conjugate_convexHullFamily_conjugates f hf]
  exact biconjugate_eq_convexFunctionClosure
    (convexHullFunctionFamily_greatest_convex_minorant _).1

open scoped BigOperators

/-- The hull of the conjugates of a nonempty finite family of proper convex functions with
the same effective-domain closure is fixed by convex-function closure. At every point its value
is attained by a convex combination of the conjugate values with that point as barycenter. -/
theorem hull_conjugates_closed_attained_of_common_domain_closure
    {n : ℕ} {ι : Type _} [Fintype ι] [Nonempty ι]
    (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) (C : Set (Fin n → ℝ))
    (hC : ∀ i, closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) = C) :
    let g : ι → (Fin n → ℝ) → EReal := fun i => fenchelConjugate (f i)
    (convexFunctionClosure (convexHullFunctionFamily g) = convexHullFunctionFamily g) ∧
      (∀ xStar : Fin n → ℝ,
        ∃ (lam : ι → ℝ) (xStar_i : ι → Fin n → ℝ),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧
            (∑ i, lam i • xStar_i i) = xStar ∧
              convexHullFunctionFamily g xStar =
                ∑ i, ((lam i : ℝ) : EReal) * g i (xStar_i i)) := by
  classical
  intro g
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let g' : Fin (Fintype.card ι) → (Fin n → ℝ) → EReal := fun k => g (e.symm k)
  have hclosed' : ∀ k, ERealFunction.ClosedConvexFunction (g' k) := by
    intro k
    have h := fenchelConjugate_closedConvex (n := n) (f := f (e.symm k))
    exact ⟨h.2, h.1⟩
  have hproper' :
      ∀ k, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g' k) := by
    intro k
    simpa [g', g] using
      (proper_fenchelConjugate_of_proper (n := n) (f := f (e.symm k)) (hf (e.symm k)))
  have hk :
      ∀ (k : Fin (Fintype.card ι)) (y : Fin n → ℝ),
        SupportFunction.coordinate C y =
          sSup {r : EReal | ∃ x : Fin n → ℝ, r = g' k (x + y) - g' k x} := by
    intro k y
    have hrec : recessionFunctionEReal (g' k) = SupportFunction.coordinate C := by
      simpa only [g', g, hC] using
        recession_conjugate_eq_support_domain_closure (f (e.symm k)) (hf (e.symm k))
    rw [← hrec, recessionFunctionEReal_eq_sSup_unrestricted]
  have hm : 0 < Fintype.card ι := by
    simpa using (Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι))
  have hcor :=
    convexHullFunctionFamily_closed_proper_recession_and_attained
      (f := g') (k := SupportFunction.coordinate C) hclosed' hproper' hk hm
  have hconv_eq : convexHullFunctionFamily g' = convexHullFunctionFamily g :=
    hullFamily_reindex e g
  have hclosed_g : ERealFunction.ClosedConvexFunction (convexHullFunctionFamily g) := by
    have hclosed_g' : ERealFunction.ClosedConvexFunction (convexHullFunctionFamily g') := hcor.1
    simpa [hconv_eq] using hclosed_g'
  have hproper_g :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (convexHullFunctionFamily g) := by
    have hproper_g' :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (convexHullFunctionFamily g') :=
      hcor.2.1
    simpa [hconv_eq] using hproper_g'
  have hbot_g : ∀ x, convexHullFunctionFamily g x ≠ (⊥ : EReal) := by
    intro x
    exact hproper_g.2.2 x (by simp)
  have hclosure :
      convexFunctionClosure (convexHullFunctionFamily g) = convexHullFunctionFamily g := by
    exact convexFunctionClosure_eq_of_closedConvexFunction (f := convexHullFunctionFamily g)
      hclosed_g hbot_g
  refine ⟨hclosure, ?_⟩
  intro xStar
  have hreach := hcor.2.2.2 xStar
  rcases hreach with ⟨lam, x', hlam, hsum, hsumx, hval⟩
  refine ⟨(fun i => lam (e i)), (fun i => x' (e i)), ?_, ?_, ?_, ?_⟩
  · intro i
    exact hlam (e i)
  · have hsum' :
        (∑ i : ι, lam (e i)) = ∑ k : Fin (Fintype.card ι), lam k := by
      refine Fintype.sum_equiv (e := e) (f := fun i => lam (e i)) (g := fun k => lam k) ?_
      intro i
      rfl
    simpa [hsum'] using hsum
  · have hsumx' :
        (∑ i : ι, lam (e i) • x' (e i)) =
          ∑ k : Fin (Fintype.card ι), lam k • x' k := by
      refine Fintype.sum_equiv (e := e)
        (f := fun i => lam (e i) • x' (e i)) (g := fun k => lam k • x' k) ?_
      intro i
      rfl
    simpa [hsumx'] using hsumx
  · have hsumr' :
        ∑ k : Fin (Fintype.card ι), ((lam k : ℝ) : EReal) * g' k (x' k) =
          ∑ i : ι, ((lam (e i) : ℝ) : EReal) * g i (x' (e i)) := by
      refine Fintype.sum_equiv (e := e.symm)
        (f := fun k => ((lam k : ℝ) : EReal) * g' k (x' k))
        (g := fun i => ((lam (e i) : ℝ) : EReal) * g i (x' (e i))) ?_
      intro k
      simp [g', g]
    simpa only [hconv_eq, hsumr'] using hval

/-- For a nonempty finite family of proper convex functions with the same effective-domain
closure, the Fenchel conjugate of the pointwise supremum is the convex hull of the conjugates.
At each dual point its value is the attained infimum of the weighted conjugate values over all
nonnegative weights of sum one and all points with that weighted barycenter. -/
theorem conjugate_sSup_eq_hull_attained_of_common_domain_closure
    {n : ℕ} {ι : Type _} [Fintype ι] [Nonempty ι] (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) (C : Set (Fin n → ℝ))
    (hC : ∀ i, closure (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) = C) :
    (fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) =
        convexHullFunctionFamily fun i => fenchelConjugate (f i)) ∧
      (∀ xStar : Fin n → ℝ,
        let S : Set EReal :=
          {r |
            ∃ (lam : ι → ℝ) (xStar_i : ι → Fin n → ℝ),
              (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧ (∑ i, (lam i) • (xStar_i i)) = xStar ∧
                r = ∑ i, ((lam i : ℝ) : EReal) * fenchelConjugate (f i) (xStar_i i)}
        fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) xStar = sInf S ∧
          ∃ r, r ∈ S ∧ sInf S = r) := by
  classical
  let g : ι → (Fin n → ℝ) → EReal := fun i => fenchelConjugate (f i)
  have hclSup :
      convexFunctionClosure (fun x => iSup (fun i => f i x)) =
        fun x => iSup (fun i => convexFunctionClosure (f i) x) :=
    closure_iSup_eq_of_common_domain_closure f hf C hC
  have hfench :
      fenchelConjugate (fun x => iSup (fun i => f i x)) =
        fenchelConjugate (fun x => iSup (fun i => convexFunctionClosure (f i) x)) := by
    have h :=
      (fenchelConjugate_eq_of_convexFunctionClosure (n := n)
        (f := fun x => iSup (fun i => f i x)))
    simpa [hclSup] using h.symm
  have h16 :
      fenchelConjugate (fun x => iSup (fun i => convexFunctionClosure (f i) x)) =
        convexFunctionClosure (convexHullFunctionFamily g) := by
    simpa [g, sSup_range] using
      (conjugate_sSup_closures f hf)
  have hclosed_attained :=
    hull_conjugates_closed_attained_of_common_domain_closure f hf C hC
  have hclosure_g :
      convexFunctionClosure (convexHullFunctionFamily g) = convexHullFunctionFamily g := by
    simpa [g] using hclosed_attained.1
  have hmain :
      fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) =
        convexHullFunctionFamily g := by
    calc
      fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) =
          fenchelConjugate (fun x => iSup (fun i => f i x)) := by
            simp [sSup_range]
      _ = fenchelConjugate (fun x => iSup (fun i => convexFunctionClosure (f i) x)) := hfench
      _ = convexFunctionClosure (convexHullFunctionFamily g) := h16
      _ = convexHullFunctionFamily g := hclosure_g
  refine ⟨?_, ?_⟩
  · simpa [g] using hmain
  · intro xStar
    let S : Set EReal :=
      {r |
        ∃ (lam : ι → ℝ) (xStar_i : ι → Fin n → ℝ),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧
            (∑ i, (lam i) • (xStar_i i)) = xStar ∧
              r = ∑ i, ((lam i : ℝ) : EReal) * g i (xStar_i i)}
    have hproper_g :
        ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g i) := by
      intro i
      simpa [g] using
        (proper_fenchelConjugate_of_proper (n := n) (f := f i) (hf i))
    have hxS :
        fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) xStar = sInf S := by
      calc
        fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) xStar =
            convexHullFunctionFamily g xStar := by
              simpa [g] using congrArg (fun h => h xStar) hmain
        _ = sInf S := by
              simpa [S] using
                (convexHullFunctionFamily_eq_sInf_convexCombination_univ
                  (f := g) hproper_g xStar)
    have hatt : ∃ (lam : ι → ℝ) (xStar_i : ι → Fin n → ℝ),
        (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧
          (∑ i, lam i • xStar_i i) = xStar ∧
            convexHullFunctionFamily g xStar =
              ∑ i, ((lam i : ℝ) : EReal) * g i (xStar_i i) := by
      simpa [g] using hclosed_attained.2 xStar
    rcases hatt with ⟨lam, xStar_i, hlam, hsum, hsumx, hval⟩
    have hrS : (∑ i, ((lam i : ℝ) : EReal) * g i (xStar_i i)) ∈ S := by
      refine ⟨lam, xStar_i, hlam, hsum, hsumx, rfl⟩
    have hsInf : sInf S = ∑ i, ((lam i : ℝ) : EReal) * g i (xStar_i i) := by
      calc
        sInf S =
            fenchelConjugate (fun x => sSup (Set.range fun i => f i x)) xStar := by
              symm
              exact hxS
        _ = convexHullFunctionFamily g xStar := by
              simpa [g] using congrArg (fun h => h xStar) hmain
        _ = ∑ i, ((lam i : ℝ) : EReal) * g i (xStar_i i) := by
              simpa using hval
    exact ⟨hxS, ⟨_, hrS, hsInf⟩⟩

end ERealConvex
