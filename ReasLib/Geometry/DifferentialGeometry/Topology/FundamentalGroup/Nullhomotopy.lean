/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_map_eq_one_of_nullhomotopic
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : f.Nullhomotopic) (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.map f x g = 1 := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  apply CategoryTheory.End.ext
  change g.toPath.map f = Path.Homotopic.Quotient.refl (f x)
  rw [← hp]
  apply Path.Homotopic.Quotient.eq.mpr
  apply (pathToCircle_nullhomotopic_iff (p.map f.continuous)).mp
  rw [pathToCircle_natural]
  exact hf.comp_left (pathToCircle p)

theorem exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (g : FundamentalGroup X x) (hg : g ≠ 1)
    (hnull : FundamentalGroup.map f x g = 1) :
    ∃ γ : freeLoop X, ¬ γ.Nullhomotopic ∧ (f.comp γ).Nullhomotopic := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  refine ⟨pathToCircle p, ?_, ?_⟩
  · intro h
    exact hg (CategoryTheory.End.ext (hp.symm.trans
      (Path.Homotopic.Quotient.eq.mpr ((pathToCircle_nullhomotopic_iff p).mp h))))
  · rw [← pathToCircle_natural]
    apply (pathToCircle_nullhomotopic_iff (p.map f.continuous)).mpr
    apply Path.Homotopic.Quotient.eq.mp
    exact congrArg (fun q => q.map f) hp |>.trans (congrArg FundamentalGroup.toPath hnull)

end DifferentialGeometry.Topology
