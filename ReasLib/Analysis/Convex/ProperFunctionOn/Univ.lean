module

public import ReasLib.Analysis.Convex.ProperFunctionOn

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
