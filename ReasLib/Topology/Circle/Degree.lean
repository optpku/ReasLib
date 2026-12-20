/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Circle.StandardLoopClass
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Ring

/-!
# Degree of circle maps

`circleDegree` is the integer winding number of the image of the positive generator
of the circle's fundamental group. It is independent of the path used to change
basepoints and is invariant under homotopy. The map `z ↦ z ^ n` has degree `n`,
and constant maps have degree zero.

For a real lift of a circle self-map along the normalized exponential covering,
the degree is the displacement of the lift from parameter zero to parameter one.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 7.
-/

public section

open scoped ContinuousMap

/-- The degree of a continuous circle self-map `f` is the lift index of the image of
`standardLoopClass 1` under the induced fundamental group map, transported from `f 1`
back to the basepoint `1` along `PathConnectedSpace.somePath`. -/
@[expose] noncomputable def circleDegree (f : C(Circle, Circle)) : ℤ :=
  circleFundamentalGroupLiftIndex <|
    FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (f 1) (1 : Circle))
      (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1))

/-- The standard notation for the degree of a self-map of the circle. -/
scoped[CircleDegree] notation "deg(" f ")" => circleDegree f

open scoped CircleDegree

/-- The fundamental group of the circle based at `1` is commutative via its
identification with the integers. -/
private lemma circleFundamentalGroup_commutative :
    Std.Commutative ((· * ·) :
      FundamentalGroup Circle (1 : Circle) →
        FundamentalGroup Circle (1 : Circle) →
          FundamentalGroup Circle (1 : Circle)) := by
  let e := Circle.intMulEquivFundamentalGroup
  refine ⟨fun g h ↦ ?_⟩
  rcases e.surjective g with ⟨a, rfl⟩
  rcases e.surjective h with ⟨b, rfl⟩
  simpa using congrArg e (mul_comm a b)

/-- Changing the basepoint from `f 1` to `1` identifies the fundamental group at
`f 1` with the commutative fundamental group at `1`. -/
private lemma circleFundamentalGroup_commutative_at_image (f : C(Circle, Circle)) :
    Std.Commutative ((· * ·) :
      FundamentalGroup Circle (f 1) →
        FundamentalGroup Circle (f 1) →
          FundamentalGroup Circle (f 1)) := by
  let c : FundamentalGroup Circle (f 1) ≃* FundamentalGroup Circle (1 : Circle) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (f 1) (1 : Circle))
  refine ⟨fun g h ↦ c.injective ?_⟩
  calc
    c (g * h) = c g * c h := by
      exact map_mul c g h
    _ = c h * c g := by
      exact circleFundamentalGroup_commutative.comm (c g) (c h)
    _ = c (h * g) := by
      rw [map_mul]

/-- Transporting the induced image of the positive generator from `f 1` to `1`
is independent of the chosen path because the circle fundamental group is abelian. -/
private lemma circle_transport_standard_generator_eq_of_paths
    (f : C(Circle, Circle)) (a b : Path (f 1) 1) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a
        (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath b
        (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1)) := by
  have hγ : FundamentalGroup.fundamentalGroupMulEquivOfPath a =
      FundamentalGroup.fundamentalGroupMulEquivOfPath b :=
    @fundamentalGroupMulEquivOfPath_eq_of_abelian Circle _ (f 1) (1 : Circle)
      (circleFundamentalGroup_commutative_at_image f) a b
  exact congrArg (fun e ↦ e (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1))) hγ

/-- Transporting the induced image of the positive generator along
`PathConnectedSpace.somePath (f 1) 1` gives the standard loop class indexed by the degree. -/
private lemma circleDegree_spec_somePath (f : C(Circle, Circle)) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (f 1) (1 : Circle))
        (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1)) =
      standardLoopClass (deg(f)) := by
  apply circleFundamentalGroupLiftIndex_injective
  rw [circleFundamentalGroupLiftIndex_standardLoop]
  simp [circleDegree]

/-- Changing the basepoint of the induced image of the positive generator along any path
from `f 1` back to `1` yields the standard loop class of winding number `deg(f)`. -/
theorem circleDegree_spec (f : C(Circle, Circle)) (a : Path (f 1) 1) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a
        (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1)) =
      standardLoopClass (deg(f)) := by
  calc
    FundamentalGroup.fundamentalGroupMulEquivOfPath a
        (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath (f 1) (1 : Circle))
          (FundamentalGroup.map f (1 : Circle) (standardLoopClass 1)) :=
      circle_transport_standard_generator_eq_of_paths f a
        (PathConnectedSpace.somePath (f 1) (1 : Circle))
    _ = standardLoopClass (deg(f)) := circleDegree_spec_somePath f

/-- The degree of a continuous self-map of the circle is invariant under homotopy. -/
theorem circleDegree_eq_of_homotopic
    (f g : C(Circle, Circle)) (h : f.Homotopic g) :
    deg(f) = deg(g) := by
  obtain ⟨H⟩ := h
  let a : Path (g 1) (1 : Circle) := PathConnectedSpace.somePath (g 1) 1
  let ι : FundamentalGroup Circle (1 : Circle) := standardLoopClass 1
  let u := FundamentalGroup.map f (1 : Circle) ι
  have hmap :
      FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt 1) u =
        FundamentalGroup.map g (1 : Circle) ι := by
    exact congrArg (fun k ↦ k ι)
      (FundamentalGroup.basepointChange_comp_map_of_homotopy f g H (1 : Circle))
  calc
    deg(f) = circleFundamentalGroupLiftIndex (standardLoopClass (deg(f))) :=
      (circleFundamentalGroupLiftIndex_standardLoop (deg(f))).symm
    _ = circleFundamentalGroupLiftIndex
        (FundamentalGroup.fundamentalGroupMulEquivOfPath ((H.evalAt 1).trans a) u) :=
      congrArg circleFundamentalGroupLiftIndex (circleDegree_spec f ((H.evalAt 1).trans a)).symm
    _ = circleFundamentalGroupLiftIndex
        (FundamentalGroup.fundamentalGroupMulEquivOfPath a
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt 1) u)) := by
      congr 1
      simpa only [MulEquiv.trans_apply] using
        congrArg (fun e ↦ e u) (fundamentalGroupMulEquivOfPath_trans (H.evalAt 1) a)
    _ = circleFundamentalGroupLiftIndex
        (FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map g (1 : Circle) ι)) :=
      congrArg circleFundamentalGroupLiftIndex
        (congrArg (fun v ↦ FundamentalGroup.fundamentalGroupMulEquivOfPath a v) hmap)
    _ = circleFundamentalGroupLiftIndex (standardLoopClass (deg(g))) :=
      congrArg circleFundamentalGroupLiftIndex (circleDegree_spec g a)
    _ = deg(g) := circleFundamentalGroupLiftIndex_standardLoop (deg(g))

/-- For the circle power map `f` of exponent `n`, transporting the image of the positive
generator from `f 1` to `1` along the cast of the reflexive path gives the standard loop
class of winding number `n`. -/
private lemma id_zpow_transported_generator (n : ℤ) :
    let f : C(Circle, Circle) := ContinuousMap.id Circle ^ n
    let hbase : f 1 = (1 : Circle) := by simp [f]
    let a : Path (f 1) (1 : Circle) := (Path.refl (1 : Circle)).cast hbase rfl
    FundamentalGroup.fundamentalGroupMulEquivOfPath a
      (FundamentalGroup.map f 1 (standardLoopClass 1)) = standardLoopClass n := by
  let f : C(Circle, Circle) := ContinuousMap.id Circle ^ n
  have hbase : f 1 = (1 : Circle) := by simp [f]
  let a : Path (f 1) (1 : Circle) := (Path.refl (1 : Circle)).cast hbase rfl
  let mapped : Path (f 1) (f 1) := (standardLoop 1).map f.continuous
  have hconj (y : Circle) (h : f 1 = y) :
      ((((Path.refl y).cast h rfl).symm.trans mapped).trans
        ((Path.refl y).cast h rfl)).Homotopic (mapped.cast h.symm h.symm) := by
    cases h
    simpa only [Path.cast_rfl_rfl, Path.refl_symm] using
      (Path.Homotopic.hcomp (Path.Homotopic.refl_trans mapped)
        (Path.Homotopic.refl (Path.refl (f 1)))).trans (Path.Homotopic.trans_refl mapped)
  change FundamentalGroup.fundamentalGroupMulEquivOfPath a
    (FundamentalGroup.fromPath ⟦mapped⟧) = standardLoopClass n
  rw [fundamentalGroupMulEquivOfPath_apply_fromPath]
  calc
    FundamentalGroup.fromPath ⟦(a.symm.trans mapped).trans a⟧ =
        FundamentalGroup.fromPath ⟦mapped.cast hbase.symm hbase.symm⟧ :=
      congrArg FundamentalGroup.fromPath (Quotient.sound (hconj 1 hbase))
    _ = FundamentalGroup.mapOfEq f hbase (standardLoopClass 1) := by
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
    _ = standardLoopClass n :=
      Circle.mapOfEq_id_zpow_standardLoopClass_one n

/-- The degree of the circle power map `z ↦ z ^ n` is `n`, the winding number of the
image of the positive generator of the fundamental group. -/
theorem circleDegree_id_zpow (n : ℤ) :
    deg(ContinuousMap.id Circle ^ n) = n := by
  let f : C(Circle, Circle) := ContinuousMap.id Circle ^ n
  have hbase : f 1 = (1 : Circle) := by simp [f]
  let a : Path (f 1) (1 : Circle) := (Path.refl (1 : Circle)).cast hbase rfl
  have hclass : standardLoopClass (deg(f)) = standardLoopClass n :=
    (circleDegree_spec f a).symm.trans (id_zpow_transported_generator n)
  have hindex := congrArg circleFundamentalGroupLiftIndex hclass
  rw [circleFundamentalGroupLiftIndex_standardLoop,
    circleFundamentalGroupLiftIndex_standardLoop] at hindex
  exact hindex

/-- Every constant self-map of the circle has degree zero: it is homotopic to the
zeroth power of the identity map because the circle is path connected. -/
theorem circleDegree_const (z : Circle) : deg(ContinuousMap.const Circle z) = 0 := by
  have h : (ContinuousMap.const Circle z).Homotopic (ContinuousMap.const Circle (1 : Circle)) :=
    ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined z 1)
  have hzero : ContinuousMap.const Circle (1 : Circle) = ContinuousMap.id Circle ^ (0 : ℤ) := by
    rw [zpow_zero]
    rfl
  calc
    deg(ContinuousMap.const Circle z) = deg(ContinuousMap.const Circle (1 : Circle)) :=
      circleDegree_eq_of_homotopic _ _ h
    _ = 0 := by
      rw [hzero]
      exact circleDegree_id_zpow 0

open scoped unitInterval
open FundamentalGroup

/-- For a real lift `F` of a continuous circle self-map along the normalized Fourier
character with `F 0 = c`, the displacement `F 1 - c` is the degree of the map. -/
theorem Circle.lift_displacement_eq_degree
    (f : C(Circle, Circle)) {c : ℝ} (hc : Real.fourierChar c = f 1)
    (F : C(ℝ, ℝ)) (hF0 : F 0 = c)
    (hF : Real.fourierChar ∘ F = f.comp ⟨Real.fourierChar, Real.continuous_fourierChar⟩) :
    F 1 - c = (deg(f) : ℝ) := by
  let a : Path (f 1) 1 :=
    (((Path.segment (0 : ℝ) c).map Real.continuous_fourierChar).cast
      fourierChar_zero_eq_one.symm hc.symm).symm
  let mappedLoop : Path (f 1) (f 1) := (standardLoop 1).map f.continuous
  let loop : Path (1 : Circle) 1 := (a.symm.trans mappedLoop).trans a
  have hpoint (t : ℝ) : Real.fourierChar (F t) = f (Real.fourierChar t) :=
    congrFun hF t
  have hcharOne : Real.fourierChar (1 : ℝ) = (1 : Circle) := by
    simpa only [Int.cast_one] using fourierChar_int_eq_one 1
  have hF1 : Real.fourierChar (F 1) = f 1 := by
    simpa only [hcharOne] using hpoint 1
  have hclass : FundamentalGroup.fromPath ⟦loop⟧ = standardLoopClass (deg(f)) := by
    -- Compute the class of the mapped standard loop after changing its basepoint.
    have hdeg := circleDegree_spec f a
    change fundamentalGroupMulEquivOfPath a (FundamentalGroup.fromPath ⟦mappedLoop⟧) =
      standardLoopClass (deg(f)) at hdeg
    rwa [fundamentalGroupMulEquivOfPath_apply_fromPath] at hdeg
  let cov := real_fourierChar_isCoveringMap
  have hfirstLift :
      cov.liftPath a.symm.toContinuousMap 0 (circle_path_start_eq_fourierChar_zero a.symm) =
        (Path.segment (0 : ℝ) c).toContinuousMap := by
    -- The initial path is the Fourier character of the straight segment from `0` to `c`.
    symm
    refine (cov.eq_liftPath_iff' _).2 ⟨funext fun s ↦ ?_, by simp⟩
    simp only [Function.comp_apply, Path.coe_toContinuousMap, a, Path.symm_symm,
      Path.cast_coe, Path.map_coe]
  have hmidStart : mappedLoop.toContinuousMap 0 = Real.fourierChar c := by
    simpa only [Path.coe_toContinuousMap, Path.source] using hc.symm
  have hmidLift :
      cov.liftPath mappedLoop.toContinuousMap c hmidStart =
        F.comp ⟨fun s : I ↦ (s : ℝ), continuous_subtype_val⟩ := by
    -- The mapped standard loop lifts to the restriction of `F` to the unit interval.
    symm
    refine (cov.eq_liftPath_iff' hmidStart).2 ⟨funext fun s ↦ ?_, by simp [hF0]⟩
    simpa only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Path.coe_toContinuousMap, mappedLoop, Path.map_coe, standardLoop_eq_fourierChar_mul,
      Int.cast_one, one_mul]
      using hpoint (s : ℝ)
  have hlastStart : a.toContinuousMap 0 = Real.fourierChar (F 1) := by
    simpa only [Path.coe_toContinuousMap, Path.source] using hF1.symm
  have hperiod : Real.fourierChar (F 1 - c) = (1 : Circle) := by
    rw [Real.fourierChar.map_sub_eq_div, hF1, hc, div_self']
  have hlastLift :
      cov.liftPath a.toContinuousMap (F 1) hlastStart =
        (Path.segment (F 1) (F 1 - c)).toContinuousMap := by
    -- The return segment is translated by the period `F 1 - c`.
    symm
    refine (cov.eq_liftPath_iff' hlastStart).2 ⟨funext fun s ↦ ?_, by simp⟩
    change Real.fourierChar ((Path.segment (F 1) (F 1 - c)) s) = a s
    have hline : (Path.segment (F 1) (F 1 - c)) s =
        (Path.segment (0 : ℝ) c) (σ s) + (F 1 - c) := by
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul,
        unitInterval.coe_symm_eq]
      ring
    simp only [hline, Real.fourierChar.map_add_eq_mul, hperiod, mul_one, a,
      Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  have liftTransEnd {x y : Circle} (p : Path (1 : Circle) x) (q : Path x y)
      {e : ℝ} (hend : cov.liftPath p.toContinuousMap 0 (circle_path_start_eq_fourierChar_zero p) 1 = e)
      (hq : q.toContinuousMap 0 = Real.fourierChar e) :
      cov.liftPath (p.trans q).toContinuousMap 0
        (circle_path_start_eq_fourierChar_zero (p.trans q)) 1 =
        cov.liftPath q.toContinuousMap e hq 1 := by
    subst e
    have coePath {u v : Circle} (r : Path u v) : (r : C(I, Circle)) = r.toContinuousMap := by
      ext s
      simp only [ContinuousMap.coe_apply, Path.coe_toContinuousMap]
    simpa only [ContinuousMap.coe_coe, Path.target, ContinuousMap.toFun_eq_coe, coePath] using
      DFunLike.congr_fun (cov.liftPath_trans fourierChar_zero_eq_one.symm p q) (1 : I)
  have hfirstEnd : cov.liftPath a.symm.toContinuousMap 0
      (circle_path_start_eq_fourierChar_zero a.symm) 1 = c := by
    rw [hfirstLift]
    exact (Path.segment (0 : ℝ) c).target
  have hprefix : cov.liftPath (a.symm.trans mappedLoop).toContinuousMap 0
      (circle_path_start_eq_fourierChar_zero (a.symm.trans mappedLoop)) 1 = F 1 := by
    rw [liftTransEnd a.symm mappedLoop hfirstEnd hmidStart, hmidLift]
    rfl
  have hloopLift : cov.liftPath loop.toContinuousMap 0
      (circle_path_start_eq_fourierChar_zero loop) 1 = F 1 - c := by
    change cov.liftPath ((a.symm.trans mappedLoop).trans a).toContinuousMap 0 _ 1 = _
    rw [liftTransEnd (a.symm.trans mappedLoop) a hprefix hlastStart, hlastLift]
    exact (Path.segment (F 1) (F 1 - c)).target
  have hindex : circleFundamentalGroupLiftIndex (FundamentalGroup.fromPath ⟦loop⟧) = deg(f) := by
    rw [hclass, circleFundamentalGroupLiftIndex_standardLoop]
  calc
    F 1 - c = cov.liftPath loop.toContinuousMap 0
        (circle_path_start_eq_fourierChar_zero loop) 1 := hloopLift.symm
    _ = (circleFundamentalGroupLiftIndex (FundamentalGroup.fromPath ⟦loop⟧) : ℝ) :=
      (circleFundamentalGroupLiftIndex_spec loop).symm
    _ = (deg(f) : ℝ) := by rw [hindex]
