/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
Source: https://github.com/qinz1yang/differential-geometry
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Topology

noncomputable def fundamentalGroupProdEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y :=
  MulEquiv.ofBijective
    ((FundamentalGroup.map ContinuousMap.fst (x, y)).prod
      (FundamentalGroup.map ContinuousMap.snd (x, y))) <| by
    constructor
    · intro p q hpq
      apply CategoryTheory.End.ext
      have hleft : Path.Homotopic.projLeft p.toPath = Path.Homotopic.projLeft q.toPath :=
        congrArg (fun r => r.1.toPath) hpq
      have hright : Path.Homotopic.projRight p.toPath = Path.Homotopic.projRight q.toPath :=
        congrArg (fun r => r.2.toPath) hpq
      change p.toPath = q.toPath
      rw [← Path.Homotopic.prod_projLeft_projRight p.toPath,
        ← Path.Homotopic.prod_projLeft_projRight q.toPath]
      exact congrArg₂ Path.Homotopic.prod hleft hright
    · rintro ⟨p, q⟩
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.prod p.toPath q.toPath), ?_⟩
      exact Prod.ext (CategoryTheory.End.ext (Path.Homotopic.projLeft_prod p.toPath q.toPath))
        (CategoryTheory.End.ext (Path.Homotopic.projRight_prod p.toPath q.toPath))

theorem fundamentalGroupProdEquiv_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    fundamentalGroupProdEquiv x y p =
      (FundamentalGroup.fromPath (Path.Homotopic.projLeft p.toPath),
        FundamentalGroup.fromPath (Path.Homotopic.projRight p.toPath)) := by
  rfl

theorem fundamentalGroupProdEquiv_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup X x) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdEquiv x y).symm (p, q) =
      FundamentalGroup.fromPath (Path.Homotopic.prod p.toPath q.toPath) := by
  apply (fundamentalGroupProdEquiv x y).injective
  rw [MulEquiv.apply_symm_apply, fundamentalGroupProdEquiv_apply]
  exact Prod.ext (CategoryTheory.End.ext (Path.Homotopic.projLeft_prod p.toPath q.toPath).symm)
    (CategoryTheory.End.ext (Path.Homotopic.projRight_prod p.toPath q.toPath).symm)

noncomputable def fundamentalGroupProdRightEquivOfSimplyConnected
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.map ContinuousMap.snd (x, y)) <| by
    constructor
    · intro p q hpq
      apply CategoryTheory.End.ext
      change p.toPath = q.toPath
      rw [← Path.Homotopic.prod_projLeft_projRight p.toPath,
        ← Path.Homotopic.prod_projLeft_projRight q.toPath]
      exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _)
        (congrArg FundamentalGroup.toPath hpq)
    · intro q
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.prod (.refl x) q.toPath), ?_⟩
      exact CategoryTheory.End.ext (Path.Homotopic.projRight_prod (.refl x) q.toPath)

theorem fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    (↑(fundamentalGroupProdRightEquivOfSimplyConnected x y) :
      FundamentalGroup (X × Y) (x, y) →* FundamentalGroup Y y) =
        FundamentalGroup.map ContinuousMap.snd (x, y) := by
  rfl

theorem fundamentalGroupProdRightEquivOfSimplyConnected_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdRightEquivOfSimplyConnected x y).symm q =
      FundamentalGroup.fromPath (Path.Homotopic.prod (.refl x) q.toPath) := by
  apply (fundamentalGroupProdRightEquivOfSimplyConnected x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact CategoryTheory.End.ext (Path.Homotopic.projRight_prod (.refl x) q.toPath).symm

end DifferentialGeometry.Topology
