/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Graph
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.Data.EReal.PositiveScaling
import ReasLib.Data.EReal.Supremum

/-!
# Joint graph convexity and sectionwise Fenchel pairings

Joint Jensen convexity of the coordinate graph of a bifunction with no bottom
values implies convexity of each decision section. It also implies that at each
fixed dual decision vector, the Fenchel conjugate of the decision section is
concave as a function of the parameter. These are the two conditions in
Rockafellar's sectionwise definition of convexity for bifunctions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- Convexity of every decision section and concavity in the parameter of every
sectionwise Fenchel pairing. -/
def IsRockafellarConvex {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  (∀ u, ERealFunction.IsJensenConvexOn Set.univ (F u)) ∧
    ∀ p, ERealFunction.IsJensenConcaveOn Set.univ (fun u => ERealConvex.fenchelConjugate (F u) p)

/-- A graph-convex bifunction without bottom values satisfies both sectionwise
inequalities in Rockafellar's definition. -/
theorem isRockafellarConvex_of_graphConvex {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hGraph : IsGraphConvex F)
    (hNoBot : ∀ u x, F u x ≠ ⊥) : IsRockafellarConvex F := by
  have hJoint (u v : Fin m → ℝ) (x y : Fin n → ℝ) {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      F (a • u + b • v) (a • x + b • y) ≤ ↑a * F u x + ↑b * F v y := by
    have h := hGraph (x := Fin.append u x) (y := Fin.append v y)
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab (Set.mem_univ _)
    simp [bifunctionGraphFunction, Pi.add_apply, Pi.smul_apply] at h
    exact h
  constructor
  · intro u x y _ _ a b ha hb hab _
    simpa only [← add_smul, hab, one_smul] using hJoint u u x y ha hb hab
  · intro p u v _ _ a b ha hb hab _
    rcases ha.eq_or_lt with rfl | ha
    · simp_all
    rcases hb.eq_or_lt with rfl | hb
    · simp_all
    let kernel (v : Fin m → ℝ) (x : Fin n → ℝ) : EReal := ↑(x ⬝ᵥ p) - F v x
    simp only [ERealConvex.fenchelConjugate, sSup_range]
    change ↑a * (⨆ x, kernel u x) + ↑b * (⨆ y, kernel v y) ≤ ⨆ z, kernel (a • u + b • v) z
    change (EReal.mulPosOrderIso a ha) (⨆ x, kernel u x) +
      (EReal.mulPosOrderIso b hb) (⨆ y, kernel v y) ≤ _
    rw [(EReal.mulPosOrderIso a ha).map_iSup (kernel u),
      (EReal.mulPosOrderIso b hb).map_iSup (kernel v), EReal.iSup_add_eq_iSup_prod]
    refine iSup_le fun ⟨x, y⟩ => le_trans ?_ (le_iSup _ (a • x + b • y))
    change ↑a * kernel u x + ↑b * kernel v y ≤ kernel (a • u + b • v) (a • x + b • y)
    by_cases hx : F u x = ⊤
    · simp [kernel, hx, EReal.coe_mul_bot_of_pos ha]
    by_cases hy : F v y = ⊤
    · simp [kernel, hy, EReal.coe_mul_bot_of_pos hb]
    let r := (F u x).toReal
    let s := (F v y).toReal
    have hr : (r : EReal) = F u x := EReal.coe_toReal hx (hNoBot u x)
    have hs : (s : EReal) = F v y := EReal.coe_toReal hy (hNoBot v y)
    have h := hJoint u v x y ha.le hb.le hab
    rw [← hr, ← hs, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h
    refine le_trans ?_ (EReal.sub_le_sub le_rfl h)
    simp only [kernel, ← hr, ← hs, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
    apply le_of_eq
    congr 1
    simp [smul_dotProduct]
    ring
end Bifunction
