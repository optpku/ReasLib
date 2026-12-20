/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
public import Mathlib.Topology.Sequences

/-!
# Norm-sequential limiting subgradients

A strong limiting subgradient of a real-valued function is the norm limit
of Fréchet subgradients at points tending to the base point with objective
values tending to the base value. The definition is equivalent to membership
in the closure of the Fréchet subgradient graph augmented with its
function-value coordinate. Constant sequences show that each Fréchet
subgradient is a strong limiting subgradient.
-/

@[expose] public section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}


/-- Value-attentive norm-sequential limiting subdifferentials of a real-valued function.
The covectors converge in the norm topology of the continuous dual. -/
def strongLimitingSubdifferentialAt (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) ∧
    ∃ q : ℕ → StrongDual ℝ E, Tendsto q atTop (𝓝 p) ∧
      ∀ n, q n ∈ frechetSubdifferentialAt f (u n)}

theorem frechetSubdifferentialAt_subset_strongLimitingSubdifferentialAt (f : E → ℝ) (x : E) :
    frechetSubdifferentialAt f x ⊆ strongLimitingSubdifferentialAt f x := by
  intro p hp
  exact ⟨fun _ => x,tendsto_const_nhds,tendsto_const_nhds,
    fun _ => p,tendsto_const_nhds,fun _ => hp⟩

theorem mem_strongLimitingSubdifferentialAt_iff_mem_closure {f : E → ℝ} {x : E} {p : StrongDual ℝ E} :
    p ∈ strongLimitingSubdifferentialAt f x ↔
      (x,f x,p) ∈ closure {a : E × ℝ × StrongDual ℝ E |
        a.2.1 = f a.1 ∧ a.2.2 ∈ frechetSubdifferentialAt f a.1} := by
  constructor
  · rintro ⟨u,hu,hfu,q,hq,hm⟩
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun n => (u n,f (u n),q n),fun n => ⟨rfl,hm n⟩,
        hu.prodMk_nhds (hfu.prodMk_nhds hq)⟩
  · intro h
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
    refine ⟨fun n => (u n).1,ht.fst_nhds,?_,fun n => (u n).2.2,
      ht.snd_nhds.snd_nhds,fun n => (hu n).2⟩
    have he : (fun n => (u n).2.1) = fun n => f (u n).1 := funext fun n => (hu n).1
    simpa only [he] using ht.snd_nhds.fst_nhds
