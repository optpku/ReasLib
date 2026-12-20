/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import ReasLib.Analysis.Convex.Bifunction.Orientation

/-!
# Effective domains of bifunctions

For an extended-real-valued bifunction, the first effective domain consists of
rows whose values are strictly above `-∞`. The second consists of columns whose
values are strictly below `+∞`. Concavity in the first variable and convexity in
the second imply convexity of the respective domains.

In finite dimensions, if the product of the effective domains is nonempty,
then each domain has nonempty relative interior.
-/

@[expose] public section

namespace Bifunction

/-- The first effective domain consists of rows that avoid `-∞` pointwise. -/
def firstEffectiveDomain {U V : Type*} (K : U → V → EReal) : Set U :=
  {u | ∀ v, (⊥ : EReal) < K u v}

/-- The second effective domain consists of columns that avoid `+∞` pointwise. -/
def secondEffectiveDomain {U V : Type*} (K : U → V → EReal) : Set V :=
  {v | ∀ u, K u v < (⊤ : EReal)}

private theorem coe_mul_ne_bot {a : ℝ} {x : EReal} (ha : 0 ≤ a) (hx : x ≠ ⊥) :
    (a : EReal) * x ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).2
    ⟨Or.inl (EReal.coe_ne_bot a), Or.inr hx, Or.inl (EReal.coe_ne_top a),
      Or.inl (EReal.coe_nonneg.2 ha)⟩

private theorem coe_mul_ne_top {a : ℝ} {x : EReal} (ha : 0 ≤ a) (hx : x ≠ ⊤) :
    (a : EReal) * x ≠ ⊤ :=
  (EReal.mul_ne_top _ _).2
    ⟨Or.inl (EReal.coe_ne_bot a), Or.inl (EReal.coe_nonneg.2 ha),
      Or.inl (EReal.coe_ne_top a), Or.inr hx⟩

/-- Concavity of every first section makes the first effective domain convex. -/
theorem convex_firstEffectiveDomain {U V : Type*} [AddCommMonoid U] [Module ℝ U]
    (K : U → V → EReal)
    (hK : ∀ v, ERealFunction.IsJensenConcaveOn Set.univ (fun u ↦ K u v)) :
    Convex ℝ (firstEffectiveDomain K) := by
  intro x hx y hy a b ha hb hab v
  have hJensen := hK v (Set.mem_univ x) (Set.mem_univ y) ha hb hab (Set.mem_univ _)
  have hx' : (⊥ : EReal) < K x v := hx v
  have hy' : (⊥ : EReal) < K y v := hy v
  exact (bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr
    ⟨coe_mul_ne_bot ha hx'.ne', coe_mul_ne_bot hb hy'.ne'⟩)).trans_le hJensen

/-- Convexity of every second section makes the second effective domain convex. -/
theorem convex_secondEffectiveDomain {U V : Type*} [AddCommMonoid V] [Module ℝ V]
    (K : U → V → EReal)
    (hK : ∀ u, ERealFunction.IsJensenConvexOn Set.univ (K u)) :
    Convex ℝ (secondEffectiveDomain K) := by
  intro x hx y hy a b ha hb hab u
  have hJensen := hK u (Set.mem_univ x) (Set.mem_univ y) ha hb hab (Set.mem_univ _)
  have hx' : K u x < (⊤ : EReal) := hx u
  have hy' : K u y < (⊤ : EReal) := hy u
  exact hJensen.trans_lt (EReal.add_lt_top (coe_mul_ne_top ha hx'.ne) (coe_mul_ne_top hb hy'.ne))

/-- A whole-space concave-convex function with nonempty product domain has nonempty relative
interior in each effective coordinate domain. -/
theorem IsConcaveConvexOn.intrinsicInterior_effectiveDomains_nonempty
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : U → V → EReal} (hK : IsConcaveConvexOn Set.univ Set.univ K)
    (hdom : (firstEffectiveDomain K ×ˢ secondEffectiveDomain K).Nonempty) :
    (intrinsicInterior ℝ (firstEffectiveDomain K)).Nonempty ∧
      (intrinsicInterior ℝ (secondEffectiveDomain K)).Nonempty := by
  obtain ⟨⟨u, v⟩, hu, hv⟩ := hdom
  exact ⟨Set.Nonempty.intrinsicInterior
      (convex_firstEffectiveDomain K (fun w ↦ hK.1 w (Set.mem_univ w))) ⟨u, hu⟩,
    Set.Nonempty.intrinsicInterior
      (convex_secondEffectiveDomain K (fun w ↦ hK.2 w (Set.mem_univ w))) ⟨v, hv⟩⟩

end Bifunction
