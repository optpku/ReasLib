/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Sequences
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Basic

/-!
# Graph closure for limiting subgradients

In a real inner-product space, a vector belongs to the limiting
subdifferential at a point exactly when the triple consisting of the
point, its function value, and the vector lies in the closure of the
corresponding Fréchet subgradient triples. The function value coordinate
enforces convergence of objective values even when the objective is
discontinuous.
-/

@[expose] public section

section

open Set Filter Topology

/- Vector limiting supports are the value-matched fiber of the closure of the
Frechet value graph. The value coordinate is essential for discontinuous objectives. -/
theorem mem_innerProductLimitingSubdifferentialAt_iff_mem_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x v : E} :
    v ∈ innerProductLimitingSubdifferentialAt f x ↔
      (x,f x,v) ∈ closure {p : E × ℝ × E |
        p.2.1 = f p.1 ∧ p.2.2 ∈ innerProductFrechetSubdifferentialAt f p.1} := by
  constructor
  · rintro ⟨a, ha, hfa, b, hb, hab⟩
    apply mem_closure_iff_seq_limit.mpr
    exact ⟨fun n => (a n,f (a n),b n),fun n => ⟨rfl,hab n⟩,
      ha.prodMk_nhds (hfa.prodMk_nhds hb)⟩
  · intro h
    obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp h
    refine ⟨fun n => (a n).1,hlim.fst_nhds,?_,fun n => (a n).2.2,hlim.snd_nhds.snd_nhds,?_⟩
    · have heq : (fun n => (a n).2.1) = fun n => f (a n).1 := funext fun n => (ha n).1
      simpa only [heq] using hlim.snd_nhds.fst_nhds
    · exact fun n => (ha n).2
