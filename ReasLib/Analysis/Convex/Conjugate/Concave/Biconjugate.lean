/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Concave
public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.FunctionClosure.Concave
import ReasLib.Order.CompleteLattice.Neg

/-!
# Concave biconjugation and closure

The concave conjugate can be computed by Fenchel conjugating the negative of
the original function and reversing the signs of the dual argument and the
result. Applying this identity twice gives that the concave biconjugate of a
concave function is its concave closure.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

public section

namespace ERealConvex

/-- Concave conjugation is convex conjugation of the negated function with the signs
of the dual variable and of the value reversed. -/
theorem concaveConjugate_eq_neg_fenchelConjugate {n : ℕ}
    (g : (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) :
    concaveConjugate g xStar = -fenchelConjugate (fun x => -g x) (-xStar) := by
  rw [fenchelConjugate_eq_neg_iInf, neg_neg]
  change sInf (Set.range fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) + -g x) = _
  rw [sInf_range]
  apply iInf_congr
  intro x
  simp [sub_eq_add_neg, dotProduct_neg, add_comm]

/-- Negating the argument of an extended-real function negates its conjugate's argument. -/
theorem fenchelConjugate_comp_neg {n : ℕ} (g : (Fin n → ℝ) → EReal) (p : Fin n → ℝ) :
    fenchelConjugate (fun x => g (-x)) p = fenchelConjugate g (-p) := by
  rw [fenchelConjugate_eq_iSup, fenchelConjugate_eq_iSup]
  rw [← iSup_comp_neg (g := fun x : Fin n → ℝ => ((x ⬝ᵥ p : ℝ) : EReal) - g (-x))]
  simp [neg_dotProduct, dotProduct_neg]

/-- The concave biconjugate of a concave function is its concave closure. -/
theorem concaveBiconjugate_eq_closure {n : ℕ} {g : (Fin n → ℝ) → EReal} (hg : ConcaveFunction g) :
    concaveConjugate (concaveConjugate g) = concaveClosure g := by
  have h : (fun y => -concaveConjugate g y) = fun y => fenchelConjugate (fun z => -g z) (-y) := by
    funext y
    rw [concaveConjugate_eq_neg_fenchelConjugate, neg_neg]
  funext x
  rw [concaveConjugate_eq_neg_fenchelConjugate, h, fenchelConjugate_comp_neg, neg_neg,
    biconjugate_eq_convexFunctionClosure hg]
  rfl

end ERealConvex
