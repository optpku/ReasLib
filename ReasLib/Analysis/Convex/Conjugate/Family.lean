/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.EpigraphHull
import ReasLib.Analysis.Convex.AffineFunction
public import ReasLib.Analysis.Convex.ProperFunctionOn

/-!
# Conjugates of convex hulls of function families

An affine function minorizes the convex hull of a family exactly when it minorizes
every member. For a family of proper convex functions on real coordinate space,
the Fenchel conjugate of the hull is the pointwise supremum of the member
conjugates. For the empty family, this supremum is constantly negative infinity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped Matrix

namespace ERealConvex

/-- The real affine functional `x ↦ x ⬝ᵥ b - μ` is a minorant of the convex hull of
an extended-real function family exactly when it minorizes every member. -/
theorem affine_le_convexHullFamily_iff {n : ℕ} {ι : Sort _}
    (f : ι → (Fin n → ℝ) → EReal) (b : Fin n → ℝ) (μ : ℝ) :
    (∀ x, ((x ⬝ᵥ b - μ : ℝ) : EReal) ≤ convexHullFunctionFamily f x) ↔
      (∀ i x, ((x ⬝ᵥ b - μ : ℝ) : EReal) ≤ f i x) := by
  obtain ⟨_, hle, hgreatest⟩ := convexHullFunctionFamily_greatest_convex_minorant f
  exact ⟨fun h i x => (h x).trans (hle i x),
    fun h => hgreatest _ (convexFunctionOn_dotProduct_sub_const b μ) h⟩

/-- A real upper bound on the Fenchel conjugate of a family's convex hull at `xStar`
is equivalent to the same upper bound on each member's conjugate at `xStar`. -/
theorem fenchelConjugate_convexHullFamily_le_coe_iff {n : ℕ} {ι : Sort _}
    (f : ι → (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) (μ : ℝ) :
    fenchelConjugate (convexHullFunctionFamily f) xStar ≤ (μ : EReal) ↔
      ∀ i, fenchelConjugate (f i) xStar ≤ (μ : EReal) := by
  rw [fenchelConjugate_le_coe_iff_affine_le, affine_le_convexHullFamily_iff]
  exact forall_congr' fun i => (fenchelConjugate_le_coe_iff_affine_le n (f i) xStar μ).symm

/-- The pointwise supremum of the Fenchel conjugates of a nonempty family of proper
convex functions on real coordinate space is everywhere distinct from `⊥`. -/
theorem sSup_range_fenchelConjugate_ne_bot {n : ℕ} {ι : Sort _} [Nonempty ι]
    (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (xStar : Fin n → ℝ) :
    sSup (Set.range fun i => fenchelConjugate (f i) xStar) ≠ (⊥ : EReal) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨x, hx⟩ := properConvexFunctionOn_effectiveDomain_nonempty (hf i)
  rw [effectiveDomain_eq] at hx
  have hi := fenchelConjugate_ne_bot_of_exists_ne_top n (f i) ⟨x, ne_of_lt hx.2⟩ xStar
  have hle : fenchelConjugate (f i) xStar ≤ sSup (Set.range fun j => fenchelConjugate (f j) xStar) :=
    le_sSup ⟨i, rfl⟩
  exact ne_of_gt ((bot_lt_iff_ne_bot.mpr hi).trans_le hle)

/-- The coordinate Fenchel conjugate of the convex hull of a family of proper convex
functions is the pointwise supremum of their conjugates. For an empty family, both sides
are constantly `⊥`. -/
theorem fenchelConjugate_convexHullFamily {n : ℕ} {ι : Sort _}
    (f : ι → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    fenchelConjugate (convexHullFunctionFamily f) =
      fun xStar => sSup (Set.range fun i => fenchelConjugate (f i) xStar) := by
  classical
  funext xStar
  by_cases hI : IsEmpty ι
  · have hHull : ∀ x, convexHullFunctionFamily f x = ⊤ :=
      ReasLib.Analysis.Convex.convexHullFunctionFamily_eq_top_of_isEmpty hI
    have hRange : Set.range (fun i => fenchelConjugate (f i) xStar) = ∅ :=
      Set.range_eq_empty_iff.mpr hI
    rw [hRange, sSup_empty]
    apply le_bot_iff.mp
    apply sSup_le
    rintro _ ⟨x, rfl⟩
    change ((x ⬝ᵥ xStar : ℝ) : EReal) - convexHullFunctionFamily f x ≤ ⊥
    rw [hHull, EReal.sub_top]
  · set s := sSup (Set.range fun i => fenchelConjugate (f i) xStar)
    apply le_antisymm
    · by_cases htop : s = ⊤
      · simp [htop]
      · have hbot : s ≠ ⊥ :=
          @sSup_range_fenchelConjugate_ne_bot n ι (not_isEmpty_iff.mp hI) f hf xStar
        have hcoe : (s.toReal : EReal) = s := EReal.coe_toReal htop hbot
        rw [← hcoe, fenchelConjugate_convexHullFamily_le_coe_iff]
        intro i
        rw [hcoe]
        exact le_sSup ⟨i, rfl⟩
    · have hle := (convexHullFunctionFamily_greatest_convex_minorant f).2.1
      refine sSup_le ?_
      rintro _ ⟨i, rfl⟩
      exact fenchelConjugate_antitone n (hle i) xStar

end ERealConvex
