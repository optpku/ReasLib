module

public import ReasLib.Analysis.Convex.FunctionOn

@[expose] public section

/-- A function is proper convex on `S` when its epigraph over `S` is convex and nonempty
and its values on `S` avoid `⊥`. The latter condition excludes vertical lines from the epigraph. -/
def ProperConvexFunctionOn {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) : Prop :=
  ConvexFunctionOn S f ∧ Set.Nonempty (epigraph S f) ∧
    ∀ x ∈ S, f x ≠ (⊥ : EReal)

/-- A convex function on `S` is proper exactly when its effective domain is nonempty
and its values there are finite. On the whole space this describes a finite convex
function on a nonempty convex domain extended by `⊤` outside that domain. -/
lemma properConvexFunctionOn_iff_effectiveDomain_nonempty_finite {n : Nat}
    (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    ProperConvexFunctionOn S f ↔
      (ConvexFunctionOn S f ∧ Set.Nonempty (effectiveDomain S f) ∧
        ∀ x ∈ effectiveDomain S f, f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal)) := by
  constructor
  · intro hproper
    rcases hproper with ⟨hconv, hne_epi, hbot⟩
    refine ⟨hconv, ?_, ?_⟩
    · exact
        (nonempty_epigraph_iff_nonempty_effectiveDomain (S := S) (f := f)).1 hne_epi
    · intro x hx
      have hxS : x ∈ S := (effectiveDomain_subset (S := S) (f := f)) hx
      have hbotx : f x ≠ (⊥ : EReal) := hbot x hxS
      have htopx : f x ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top (S := S) (f := f) hx
      exact ⟨hbotx, htopx⟩
  · intro h
    rcases h with ⟨hconv, hne_dom, hfinite⟩
    refine ⟨hconv, ?_, ?_⟩
    · rcases hne_dom with ⟨x, hx⟩
      rcases hx with ⟨μ, hμ⟩
      exact ⟨(x, μ), hμ⟩
    · intro x hxS
      by_cases hx_dom : x ∈ effectiveDomain S f
      · exact (hfinite x hx_dom).1
      · exact not_mem_effectiveDomain_imp_ne_bot (S := S) (f := f) hxS hx_dom

/-- A convex function which is not proper is improper. -/
def ImproperConvexFunctionOn {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) : Prop :=
  ConvexFunctionOn S f ∧ ¬ ProperConvexFunctionOn S f
