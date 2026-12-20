/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn

/-!
# Proper convex functions on the whole space

On a real coordinate space, proper convexity on `Set.univ` is equivalent to convexity of
the real-height epigraph together with properness of the extended-real function.
On the whole space, the restricted epigraph is the real-height epigraph, and its
nonemptiness is equivalent to nonemptiness of the effective domain. The module also
provides a direct lemma extracting extended-real properness from proper convexity.
-/

@[expose] public section

/-- On the whole coordinate space, being proper convex is equivalent to properness as an
extended-real-valued function together with convexity of its real epigraph. -/
theorem properConvexFunctionOn_univ_iff {n : ℕ} {f : (Fin n → ℝ) → EReal} :
    ProperConvexFunctionOn Set.univ f ↔ IsProperExtendedRealFunction f ∧ is_convex_function f := by
  have hconv : ConvexFunctionOn Set.univ f ↔ is_convex_function f := by
    change Convex ℝ (epigraph Set.univ f) ↔ Convex ℝ (realEpigraph f)
    rw [epigraph_univ_eq_realEpigraph]
  have hne : (epigraph Set.univ f).Nonempty ↔ (effective_domain f).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact nonempty_epigraph_iff_nonempty_effectiveDomain Set.univ f
  constructor
  · intro hf
    exact ⟨⟨fun x ↦ hf.2.2 x (Set.mem_univ x), hne.mp hf.2.1⟩, hconv.mp hf.1⟩
  · rintro ⟨hp, hc⟩
    exact ⟨hconv.mpr hc, hne.mpr hp.effective_domain_nonempty, fun x _ ↦ hp.ne_bot x⟩

/-- A proper convex function on the whole coordinate space is proper as an extended-real-valued
function. -/
theorem ProperConvexFunctionOn.isProperExtendedRealFunction {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf : ProperConvexFunctionOn Set.univ f) :
    IsProperExtendedRealFunction f :=
  (properConvexFunctionOn_univ_iff.mp hf).1
