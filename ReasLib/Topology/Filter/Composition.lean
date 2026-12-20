/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib

/-!
# Composition of limits within sets

Let `f` map a real set `A` into a real set `B` and tend to `b` as its
argument approaches `a` within `A`. This makes `f` tend to the neighborhood
filter at `b` within `B`, so a limit of `g` along that filter gives the
corresponding limit of `g ∘ f` within `A`. The limit of `g` may be an
extended real number.

## References

* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I*,
  Chapter 3, Section 5.
-/

@[expose] public section

open Filter

namespace Topology.Filter

/-- If `f` maps `A` into `B`, converges to `b` along `nhdsWithin a A`, and `g` converges to `c` along `nhdsWithin b B`, then `g ∘ f` converges to `c` along `nhdsWithin a A`. -/
lemma tendsto_comp_nhdsWithin_of_mapsTo {A B : Set ℝ} {f : ℝ → ℝ} {g : ℝ → EReal}
    {a b : ℝ} {c : EReal}
    (_ha : ClusterPt a (Filter.principal A)) (_hb : ClusterPt b (Filter.principal B))
    (hf_map : Set.MapsTo f A B)
    (hf : Tendsto f (nhdsWithin a A) (nhds b))
    (hg : Tendsto g (nhdsWithin b B) (nhds c))
    (_hbmem : b ∈ B → g b = c) :
    Tendsto (fun x => g (f x)) (nhdsWithin a A) (nhds c) := by
  have hA : ∀ᶠ x in nhdsWithin a A, x ∈ A :=
    (mem_inf_of_right (f := nhds a) (g := 𝓟 A) (s := A) (by simp))
  have hB : ∀ᶠ x in nhdsWithin a A, f x ∈ B := by
    refine hA.mono ?_
    intro x hx
    exact hf_map hx
  have hfB : Tendsto f (nhdsWithin a A) (𝓟 B) :=
    (tendsto_principal.2 hB)
  have hf' : Tendsto f (nhdsWithin a A) (nhdsWithin b B) :=
    (tendsto_inf.2 ⟨hf, hfB⟩)
  exact hg.comp hf'

end Topology.Filter
