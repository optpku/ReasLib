module

public import ReasLib.Analysis.Convex.EffectiveDomain

@[expose] public section

open Filter
open scoped Topology

universe u

variable {E : Type u}

section

variable [TopologicalSpace E] (g : E → EReal)

/- Definition 2.4: an extended-real-valued function is continuous over its domain exactly when it
is continuous on its effective domain in the canonical mathlib sense `ContinuousOn g
(effective_domain g)`. -/
#check (ContinuousOn g (effective_domain g))

end

section

variable [TopologicalSpace E] [FirstCountableTopology E] {g : E → EReal}

/- Definition 2.4: in a first-countable domain, continuity on the effective domain is equivalent
to preservation of limits of sequences valued in that domain. -/
#check (_root_.continuousOn_effective_domain_iff_subtype_seq_tendsto :
    ContinuousOn g (effective_domain g) ↔
      ∀ x : ℕ → effective_domain g, ∀ xstar : effective_domain g,
        Tendsto (fun n ↦ (x n : E)) atTop (𝓝 (xstar : E)) →
          Tendsto (fun n ↦ g (x n : E)) atTop (𝓝 (g (xstar : E))))

end
end
