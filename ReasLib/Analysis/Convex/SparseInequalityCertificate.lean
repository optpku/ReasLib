/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
-/

module

public import ReasLib.Analysis.Convex.RecessionFunction.Sublevel
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import ReasLib.Analysis.Convex.RecessionCone.Calculus
public import ReasLib.Analysis.Convex.Conjugate.FamilyClosure
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.Conjugate.DomainSupport
import ReasLib.Analysis.Convex.Conjugate.Scaling
import ReasLib.Analysis.Convex.EpigraphHull.Caratheodory
import ReasLib.Analysis.Convex.Orthant
import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.Cone.Separation
import ReasLib.Analysis.Convex.ExtendedIndicator.Recession
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.AffineMinorant.Proper
import ReasLib.Analysis.Convex.AffineMinorant.Envelope
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Analysis.Convex.RightScalarMultiple
import ReasLib.Analysis.Convex.HomogeneousHull
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.RecessionCone.Set
import ReasLib.Analysis.Convex.RayOrder
import ReasLib.Data.EReal.RealBounds
import Mathlib.Analysis.Convex.StdSimplex
import ReasLib.Data.EReal.FiniteSum
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Sparse infeasibility certificates for convex inequalities

For a family of closed proper convex functions on `ℝⁿ`, consider the system
`fᵢ(x) ≤ 0` on a nonempty closed convex set `C`. If `C` has no nonzero
recession direction along which every `fᵢ` is nonincreasing, exactly one of
two alternatives holds. The system is feasible, or a nonnegative weighted
sum of at most `n + 1` constraints has a uniform positive lower bound on `C`.

The file also relates finite and finitely supported representations of these
certificates and derives feasibility from strict feasibility at every positive
tolerance for subfamilies of size at most `n + 1`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 21.
-/

public section

open scoped BigOperators Matrix Pointwise Topology
open ERealFunction ERealConvex ReasLib.Analysis.Convex

namespace ConvexInequality

set_option linter.unnecessarySimpa false

/-- A nonempty convex upward-closed set that excludes zero admits a nonzero nonnegative normal
supporting it above level zero and the open negative orthant below that level. -/
private theorem exists_oriented_upper_support
    {l : ℕ}
    (U : Set (Fin l → ℝ))
    (hUconv : Convex ℝ U)
    (hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (hUne : U.Nonempty)
    (_hzeroMemClosureU : (fun _ : Fin l => (0 : ℝ)) ∈ closure U)
    (hzeroNotMemU : (fun _ : Fin l => (0 : ℝ)) ∉ U) :
    ∃ lamAffine : Fin l → ℝ, ∃ β : ℝ,
      (∀ j : Fin l, 0 ≤ lamAffine j) ∧
        lamAffine ≠ 0 ∧
          0 ≤ β ∧
            (∀ u : Fin l → ℝ, u ∈ U → β ≤ u ⬝ᵥ lamAffine) ∧
              (∀ o : Fin l → ℝ, (∀ j : Fin l, o j < 0) → o ⬝ᵥ lamAffine ≤ β) := by
  obtain ⟨b, hb, hbne, hU⟩ := exists_nonneg_support_of_upperSet_zero_not_mem
    U hUconv hUupper hUne hzeroNotMemU
  exact ⟨b, 0, hb, hbne, le_rfl, fun u hu => by simpa [dotProduct, mul_comm] using hU u hu,
    fun o ho => Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (ho j).le (hb j)⟩


/-- Intersecting `C` with one nonpositive sublevel preserves
closedness and convexity. -/
private theorem closed_convex_inter_zeroSublevel
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (i : I) :
    IsClosed (C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}) ∧
      Convex ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}) := by
  rcases (sublevel_closed_convex_of_closedConvex (f := f i) ⟨(hfProper i).1,
      (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ 0) with
    ⟨hsub_closed, hsub_convex⟩
  exact ⟨hCclosed.inter hsub_closed, hCconvex.inter hsub_convex⟩

/-- `recessionConeEReal` is closed in finite dimensions for
closed proper convex data. -/
private theorem isClosed_recessionConeEReal
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hfProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hfClosed : IsClosed {p : (Fin n → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsClosed (recessionConeEReal (F := (Fin n → ℝ)) f) := by
  obtain ⟨α, _, hEq⟩ := ERealFunction.exists_sublevel_eq_recessionConeEReal f hfProper hfClosed
  rw [hEq]
  exact recessionCone_isClosed_of_closed
    (sublevel_closed_convex_of_closedConvex
      ⟨hfProper.1, (lowerSemicontinuous_iff_isClosed_real_epigraph f).2 hfClosed⟩ α).1


/-- Any nonzero direction lying in the recession cone of `C` and
in every nonpositive sublevel set would contradict the original no-common-recession
hypothesis. -/
private theorem false_of_common_zeroSublevel_direction
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    {d : Fin n → ℝ}
    (hd_ne : d ≠ 0)
    (hdC : d ∈ Set.rayRecessionCone ℝ C)
    (hdSub : ∀ i : I, d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f i x ≤ (0 : EReal)})
    (hsub_nonempty : ∀ i : I, ({x : Fin n → ℝ | f i x ≤ (0 : EReal)} : Set (Fin n → ℝ)).Nonempty) :
    False := by
  apply hNoCommonRecession
  refine ⟨d, hd_ne, hdC, ?_⟩
  intro i x t ht
  exact ERealFunction.ray_le_of_mem_recessionCone_sublevel (f i) (hfProper i) (hfClosed i) 0
    (hsub_nonempty := hsub_nonempty i) (hd := hdSub i) x t ht

/-- The no-common-recession contradiction is invariant under
replacing the nonpositive sublevel sets `{fᵢ ≤ 0}` by any common real level
sets `{fᵢ ≤ α}`. -/
private theorem false_of_common_sublevel_direction
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (α : ℝ)
    {d : Fin n → ℝ}
    (hd_ne : d ≠ 0)
    (hdC : d ∈ Set.rayRecessionCone ℝ C)
    (hdSub : ∀ i : I, d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f i x ≤ (α : EReal)})
    (hsub_nonempty : ∀ i : I, ({x : Fin n → ℝ | f i x ≤ (α : EReal)} : Set (Fin n → ℝ)).Nonempty) :
    False := by
  apply hNoCommonRecession
  refine ⟨d, hd_ne, hdC, ?_⟩
  intro i x t ht
  exact ERealFunction.ray_le_of_mem_recessionCone_sublevel
    (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i)
    (α := α) (hsub_nonempty := hsub_nonempty i) (hd := hdSub i) x t ht

/-- If the index type is empty, primal feasibility is immediate
from nonemptiness of `C`. -/
theorem feasible_of_isEmpty {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (f : I → (Fin n → ℝ) → EReal)
    (hI : IsEmpty I) :
    ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal) := by
  -- Extract a point in `C`; all index-quantified inequalities are vacuous.
  rcases hCnonempty with ⟨x, hxC⟩
  refine ⟨x, hxC, ?_⟩
  intro i
  exact False.elim (hI.false i)

/-- If the index type is empty, no dual certificate can exist,
because every finitely-supported multiplier is zero and thus cannot dominate a positive `ε`. -/
theorem no_positiveMargin_of_isEmpty {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (f : I → (Fin n → ℝ) → EReal)
    (hI : IsEmpty I) :
    ¬ ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  intro hDual
  rcases hDual with ⟨lam, -, ε, hε, hineq⟩
  rcases hCnonempty with ⟨x0, hx0C⟩
  -- Every coordinate of `lam` is vacuous, so `lam = 0` and the weighted sum is zero.
  have hlamZero : lam = 0 := by
    ext i
    exact False.elim (hI.false i)
  have hsumZero :
      Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x0) = (0 : EReal) := by
    simp [hlamZero]
  -- Evaluating the dual inequality at `x0 ∈ C` yields `ε ≤ 0`, impossible for `ε > 0`.
  have hεle0 : ((ε : ℝ) : EReal) ≤ (0 : EReal) := by
    have hAtPoint :
        ((ε : ℝ) : EReal) ≤
          Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x0) :=
      hineq x0 hx0C
    simpa [hsumZero] using hAtPoint
  have hεPosEReal : (0 : EReal) < ((ε : ℝ) : EReal) := by
    exact_mod_cast hε
  exact (not_le_of_gt hεPosEReal) hεle0

/-- A primal witness excludes every dual certificate. -/
theorem no_positiveMargin_of_feasible {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hPrimal :
      ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal))
    (hDual :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    False := by
  rcases hPrimal with ⟨x0, hx0C, hx0Nonpos⟩
  rcases hDual with ⟨lam, hlamNonneg, ε, hε, hineq⟩
  -- At the primal witness, each weighted term is nonpositive, so the finite sum is `≤ 0`.
  have hsumNonpos :
      Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x0) ≤ (0 : EReal) := by
    refine Finset.sum_nonpos ?_
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast hlamNonneg i) (hx0Nonpos i)
  have hεle0 : ((ε : ℝ) : EReal) ≤ (0 : EReal) := by
    exact le_trans (hineq x0 hx0C) hsumNonpos
  have hεPosEReal : (0 : EReal) < ((ε : ℝ) : EReal) := by
    exact_mod_cast hε
  exact (not_le_of_gt hεPosEReal) hεle0

/-- Package an injectively indexed finite margin certificate as finitely supported
nonnegative weights with a uniform positive lower bound on the weighted sum over `C`. -/
theorem finsuppMargin_of_finiteMargin {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hfinite :
      ∃ m : ℕ, ∃ idx : Fin m → I, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ w j) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ x : Fin n → ℝ, x ∈ C →
            ((ε : ℝ) : EReal) ≤
              Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  rcases hfinite with ⟨m, idx, hidx, w, hw_nonneg, ε, hε, hmargin⟩
  let wF : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm w
  let lam : I →₀ ℝ := Finsupp.embDomain ⟨idx, hidx⟩ wF
  refine ⟨lam, ?_, ε, hε, ?_⟩
  · -- prove coefficient nonnegativity by expanding `mapDomain` pointwise.
    intro i
    by_cases hi : i ∈ Set.range idx
    · rcases hi with ⟨j, rfl⟩
      have hwF_nonneg : 0 ≤ wF j := by
        simpa [wF] using hw_nonneg j
      have hlam_apply : lam (idx j) = wF j := by
        simpa [lam] using Finsupp.embDomain_apply_self ⟨idx, hidx⟩ wF j
      simpa [hlam_apply] using hwF_nonneg
    · have hlam_zero : lam i = 0 := by
        simpa [lam] using Finsupp.embDomain_notin_range ⟨idx, hidx⟩ wF i hi
      simpa [hlam_zero]
  · intro x hxC
    -- transport the weighted sum through `embDomain`, then expand
    -- from `Finsupp.sum` to a finite-type sum over `Fin m`.
    have hsumEq :
        Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) =
          ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
      calc
        Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)
            = lam.sum (fun i a => ((a : ℝ) : EReal) * f i x) := by
              rfl
        _ = wF.sum (fun j a => ((a : ℝ) : EReal) * f (idx j) x) := by
              simpa [lam] using
                (Finsupp.sum_embDomain
                  (v := wF) (f := ⟨idx, hidx⟩)
                  (g := fun i a => ((a : ℝ) : EReal) * f i x))
        _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
              calc
                wF.sum (fun j a => ((a : ℝ) : EReal) * f (idx j) x) =
                    ∑ j : Fin m, ((wF j : ℝ) : EReal) * f (idx j) x := by
                      simpa using
                        (Finsupp.sum_fintype
                          wF
                          (fun j a => ((a : ℝ) : EReal) * f (idx j) x)
                          (by intro j; simp))
                _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
                      simp [wF]
    simpa [hsumEq] using hmargin x hxC

/-- Convert a `Finsupp` dual-margin certificate into a finite
indexed certificate with injective indexing. -/
theorem finiteMargin_of_finsuppMargin {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hDual :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    ∃ m : ℕ, ∃ idx : Fin m → I, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
      (∀ j : Fin m, 0 ≤ w j) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ x : Fin n → ℝ, x ∈ C →
            ((ε : ℝ) : EReal) ≤
              ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
  classical
  rcases hDual with ⟨lam, hlamNonneg, ε, hε, hmargin⟩
  -- isolate the algebraic repackaging (`Finsupp` ↔ finite indexing)
  -- from the analytic extraction/sparsification bridge that remains upstream.
  let s : Finset I := lam.support
  let m : ℕ := s.card
  let e : s ≃ Fin m := Finset.equivFin s
  let idx : Fin m → I := fun j => (e.symm j : I)
  let w : Fin m → ℝ := fun j => lam (idx j)
  have hidx : Function.Injective idx := by
    intro j1 j2 hEq
    have hSubtypeEq : e.symm j1 = e.symm j2 := by
      exact Subtype.ext hEq
    exact e.symm.injective hSubtypeEq
  have hwNonneg : ∀ j : Fin m, 0 ≤ w j := by
    intro j
    exact hlamNonneg (idx j)
  refine ⟨m, idx, hidx, w, hwNonneg, ε, hε, ?_⟩
  intro x hxC
  -- Reindex the finite support sum along the equivalence `Fin m ≃ lam.support`.
  have hsumEq :
      (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) =
        Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
    calc
      (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) =
          ∑ j : Fin m, ((lam (idx j) : ℝ) : EReal) * f (idx j) x := by
            simp [w]
      _ = ∑ i : s, ((lam i : ℝ) : EReal) * f i x := by
            refine (Fintype.sum_equiv e.symm
              (fun j : Fin m => ((lam (idx j) : ℝ) : EReal) * f (idx j) x)
              (fun i : s => ((lam i : ℝ) : EReal) * f i x) ?_)
            intro j
            simp [idx]
      _ = Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
            simpa using
              (Finset.sum_attach s (fun i : I => ((lam i : ℝ) : EReal) * f i x))
  have hmarginOnSupport :
      ((ε : ℝ) : EReal) ≤ Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
    simpa [s] using hmargin x hxC
  calc
    ((ε : ℝ) : EReal) ≤ Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) :=
      hmarginOnSupport
    _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := hsumEq.symm

/-- Package a sparse finite-index margin certificate into a
support-bounded `Finsupp` certificate, preserving the cardinal bound `≤ n + 1`. -/
theorem boundedFinsuppMargin_of_sparseFiniteMargin
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hfiniteSparse :
      ∃ m : ℕ, m ≤ n + 1 ∧
        ∃ idx : Fin m → I, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
          (∀ j : Fin m, 0 ≤ w j) ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ, x ∈ C →
                ((ε : ℝ) : EReal) ≤
                  ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  rcases hfiniteSparse with ⟨m, hm_le, idx, hidx, w, hw_nonneg, ε, hε, hmargin⟩
  let wF : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm w
  let lam : I →₀ ℝ := Finsupp.embDomain ⟨idx, hidx⟩ wF
  refine ⟨lam, ?_, ?_, ε, hε, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range idx
    · rcases hi with ⟨j, rfl⟩
      have hwF_nonneg : 0 ≤ wF j := by
        simpa [wF] using hw_nonneg j
      have hlam_apply : lam (idx j) = wF j := by
        simpa [lam] using Finsupp.embDomain_apply_self ⟨idx, hidx⟩ wF j
      simpa [hlam_apply] using hwF_nonneg
    · have hlam_zero : lam i = 0 := by
        simpa [lam] using Finsupp.embDomain_notin_range ⟨idx, hidx⟩ wF i hi
      simpa [hlam_zero]
  · have hsupport :
        lam.support = Finset.map ⟨idx, hidx⟩ wF.support := by
      simpa [lam] using Finsupp.support_embDomain (f := ⟨idx, hidx⟩) (v := wF)
    have hcard_le_m : lam.support.card ≤ m := by
      calc
        lam.support.card = (Finset.map ⟨idx, hidx⟩ wF.support).card := by
          simpa [hsupport]
        _ = wF.support.card := by
          simpa using (Finset.card_map (f := ⟨idx, hidx⟩) (s := wF.support))
        _ ≤ Fintype.card (Fin m) := Finset.card_le_univ wF.support
        _ = m := by simp
    exact le_trans hcard_le_m hm_le
  · intro x hxC
    have hsumEq :
        Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) =
          ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
      calc
        Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)
            = lam.sum (fun i a => ((a : ℝ) : EReal) * f i x) := by
              rfl
        _ = wF.sum (fun j a => ((a : ℝ) : EReal) * f (idx j) x) := by
              simpa [lam] using
                (Finsupp.sum_embDomain
                  (v := wF) (f := ⟨idx, hidx⟩)
                  (g := fun i a => ((a : ℝ) : EReal) * f i x))
        _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
              calc
                wF.sum (fun j a => ((a : ℝ) : EReal) * f (idx j) x) =
                    ∑ j : Fin m, ((wF j : ℝ) : EReal) * f (idx j) x := by
                      simpa using
                        (Finsupp.sum_fintype
                          wF
                          (fun j a => ((a : ℝ) : EReal) * f (idx j) x)
                          (by intro j; simp))
                _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
                      simp [wF]
    simpa [hsumEq] using hmargin x hxC

/-- Finite intersections of closed sets remain closed. -/
private theorem isClosed_finset_iInter
    {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ))
    (t : Finset I)
    (hClosed : ∀ i ∈ t, IsClosed (C i)) :
    IsClosed (⋂ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using (isClosed_univ : IsClosed (Set.univ : Set (Fin n → ℝ)))
  | @insert i t hi hih =>
      have hSet :
          (⋂ j ∈ insert i t, C j) = C i ∩ ⋂ j ∈ t, C j := by
        ext x
        simp [hi]
      rw [hSet]
      exact (hClosed i (by simp)).inter (hih (by
        intro j hj
        exact hClosed j (by simp [hj])))

/-- Finite intersections of convex sets remain convex. -/
private theorem convex_finset_iInter
    {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ))
    (t : Finset I)
    (hConv : ∀ i ∈ t, Convex ℝ (C i)) :
    Convex ℝ (⋂ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℝ)))
  | @insert i t hi hih =>
      have hSet :
          (⋂ j ∈ insert i t, C j) = C i ∩ ⋂ j ∈ t, C j := by
        ext x
        simp [hi]
      rw [hSet]
      exact (hConv i (by simp)).inter (hih (by
        intro j hj
        exact hConv j (by simp [hj])))

/-- In `Fin n → ℝ`, boundedness is equivalent to trivial recession
cone for nonempty closed convex sets. -/
private theorem bounded_iff_recession_eq_zero
    {n : ℕ}
    (S : Set (Fin n → ℝ))
    (hSne : S.Nonempty)
    (hSclosed : IsClosed S)
    (hSconv : Convex ℝ S) :
    Bornology.IsBounded S ↔ Set.rayRecessionCone ℝ S = ({0} : Set (Fin n → ℝ)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let S' : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' S
  have hS'ne : S'.Nonempty := by
    rcases hSne with ⟨x, hx⟩
    refine ⟨e.symm x, ?_⟩
    refine ⟨x, hx, ?_⟩
    simp
  have hS'closed : IsClosed S' := by
    simpa [S'] using (Homeomorph.isClosed_image e.symm.toHomeomorph).2 hSclosed
  have hS'conv : Convex ℝ S' := by
    simpa [S'] using
      (Convex.linear_image hSconv
        (e.symm.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
  have hImageS : e '' S' = S := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, hyx⟩
      rcases hy with ⟨z, hz, hyz⟩
      have hzEq : z = x := by
        calc
          z = e (e.symm z) := by simp
          _ = e y := by simpa [hyz]
          _ = x := hyx
      simpa [hzEq] using hz
    · intro hx
      refine ⟨e.symm x, ?_, ?_⟩
      · refine ⟨x, hx, ?_⟩
        simp
      · simp
  have hRecEq : Set.rayRecessionCone ℝ S = e '' Set.rayRecessionCone ℝ S' := by
    have hEq := Set.rayRecessionCone_image_linearEquiv (e := e.toLinearEquiv) (C := S')
    simpa [hImageS] using hEq
  have hZeroImage :
      e '' ({0} : Set (EuclideanSpace ℝ (Fin n))) = ({0} : Set (Fin n → ℝ)) := by
    ext y
    constructor
    · intro hy
      rcases hy with ⟨x, hx, hxy⟩
      have hx0 : x = 0 := by
        simpa [Set.mem_singleton_iff] using hx
      subst hx0
      simp at hxy
      simpa [hxy]
    · intro hy
      have hy0 : y = 0 := by
        simpa [Set.mem_singleton_iff] using hy
      subst hy0
      refine ⟨0, ?_, ?_⟩
      · simp
      · simp
  constructor
  · intro hSbdd
    have hS'bounded : Bornology.IsBounded S' := by
      simpa [S'] using (e.symm.lipschitz.isBounded_image hSbdd)
    have hRecS' : Set.rayRecessionCone ℝ S' = ({0} : Set (EuclideanSpace ℝ (Fin n))) :=
      (_root_.bounded_iff_recessionCone_eq_singleton_zero (C := S') hS'ne hS'closed hS'conv).1 hS'bounded
    calc
      Set.rayRecessionCone ℝ S = e '' Set.rayRecessionCone ℝ S' := hRecEq
      _ = e '' ({0} : Set (EuclideanSpace ℝ (Fin n))) := by simp [hRecS']
      _ = ({0} : Set (Fin n → ℝ)) := hZeroImage
  · intro hRecS
    have hRecEqSymm : Set.rayRecessionCone ℝ S' = e.symm '' Set.rayRecessionCone ℝ S := by
      simpa [S'] using Set.rayRecessionCone_image_linearEquiv (e := e.symm.toLinearEquiv) (C := S)
    have hZeroImageSymm :
        e.symm '' ({0} : Set (Fin n → ℝ)) = ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
      ext y
      constructor
      · intro hy
        rcases hy with ⟨x, hx, hxy⟩
        have hx0 : x = 0 := by
          simpa [Set.mem_singleton_iff] using hx
        subst hx0
        simp at hxy
        simpa [hxy]
      · intro hy
        have hy0 : y = 0 := by
          simpa [Set.mem_singleton_iff] using hy
        subst hy0
        refine ⟨0, ?_, ?_⟩
        · simp
        · simp
    have hRecS' : Set.rayRecessionCone ℝ S' = ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
      calc
        Set.rayRecessionCone ℝ S' = e.symm '' Set.rayRecessionCone ℝ S := hRecEqSymm
        _ = e.symm '' ({0} : Set (Fin n → ℝ)) := by simp [hRecS]
        _ = ({0} : Set (EuclideanSpace ℝ (Fin n))) := hZeroImageSymm
    have hS'bounded : Bornology.IsBounded S' :=
      (_root_.bounded_iff_recessionCone_eq_singleton_zero (C := S') hS'ne hS'closed hS'conv).2 hRecS'
    have hSboundedImage : Bornology.IsBounded (e '' S') := e.lipschitz.isBounded_image hS'bounded
    simpa [hImageS] using hSboundedImage

/-- The recession cone of a finite nonempty intersection is the
finite intersection of the recession cones. -/
private theorem recessionCone_finset_iInter
    {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ))
    (t : Finset I)
    (hClosed : ∀ i ∈ t, IsClosed (C i))
    (hConv : ∀ i ∈ t, Convex ℝ (C i))
    (hNonemptyInter : (⋂ i ∈ t, C i).Nonempty) :
    Set.rayRecessionCone ℝ (⋂ i ∈ t, C i) = ⋂ i ∈ t, Set.rayRecessionCone ℝ (C i) := by
  by_cases ht : t.Nonempty
  · have htne : (t : Set I).Nonempty := ht
    have hNonemptySubtype : (⋂ i : ↑(t : Set I), C i.1).Nonempty := by
      simpa using hNonemptyInter
    have hClosedSubtype : ∀ i : ↑(t : Set I), IsClosed (C i.1) := by
      intro i
      exact hClosed i.1 i.2
    have hConvSubtype : ∀ i : ↑(t : Set I), Convex ℝ (C i.1) := by
      intro i
      exact hConv i.1 i.2
    have hRecSubtype :
        Set.rayRecessionCone ℝ (⋂ i : ↑(t : Set I), C i.1) =
          ⋂ i : ↑(t : Set I), Set.rayRecessionCone ℝ (C i.1) :=
      recessionCone_iInter_eq_iInter (fun i : ↑(t : Set I) => C i.1) hClosedSubtype hConvSubtype hNonemptySubtype
    have hInterEq : (⋂ i : ↑(t : Set I), C i.1) = (⋂ i ∈ t, C i) := by
      ext x
      simp
    have hRecInterEq :
        (⋂ i : ↑(t : Set I), Set.rayRecessionCone ℝ (C i.1)) =
          (⋂ i ∈ t, Set.rayRecessionCone ℝ (C i)) := by
      ext x
      simp
    calc
      Set.rayRecessionCone ℝ (⋂ i ∈ t, C i) = Set.rayRecessionCone ℝ (⋂ i : ↑(t : Set I), C i.1) := by
        rw [hInterEq]
      _ = ⋂ i : ↑(t : Set I), Set.rayRecessionCone ℝ (C i.1) := hRecSubtype
      _ = ⋂ i ∈ t, Set.rayRecessionCone ℝ (C i) := hRecInterEq
  · have htEmpty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    subst htEmpty
    ext x
    simp [Set.mem_rayRecessionCone_iff]

/-- Compactness on the unit sphere yields a finite subfamily whose
recession-cone intersection is already `{0}`. -/
private theorem exists_finset_trivial_recession
    {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ))
    (hClosed : ∀ i : I, IsClosed (C i))
    (hNoCommon : (⋂ i : I, Set.rayRecessionCone ℝ (C i)) = ({0} : Set (Fin n → ℝ))) :
    ∃ t : Finset I, (⋂ i ∈ t, Set.rayRecessionCone ℝ (C i)) = ({0} : Set (Fin n → ℝ)) := by
  classical
  let sphereOne : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  have hSphereInterEmpty :
      sphereOne ∩ (⋂ i : I, Set.rayRecessionCone ℝ (C i)) = (∅ : Set (Fin n → ℝ)) := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    intro x hx
    rcases hx with ⟨hxSphere, hxInter⟩
    have hxZeroSet : x ∈ ({0} : Set (Fin n → ℝ)) := by
      simpa [hNoCommon] using hxInter
    have hx0 : x = 0 := by
      simpa [Set.mem_singleton_iff] using hxZeroSet
    have hNormEq : ‖x‖ = 1 := by
      simpa [sphereOne, Metric.sphere, dist_eq_norm] using hxSphere
    have : (0 : ℝ) = 1 := by
      simpa [hx0] using hNormEq
    norm_num at this
  have hClosedRec : ∀ i : I, IsClosed (Set.rayRecessionCone ℝ (C i)) := by
    intro i
    exact recessionCone_isClosed_of_closed (C := C i) (hClosed i)
  have hcompact : IsCompact sphereOne := by
    simpa [sphereOne] using (isCompact_sphere (0 : Fin n → ℝ) (1 : ℝ))
  rcases hcompact.elim_finite_subfamily_closed
      (t := fun i : I => Set.rayRecessionCone ℝ (C i)) hClosedRec hSphereInterEmpty with ⟨u, huEmpty⟩
  refine ⟨u, ?_⟩
  apply Set.Subset.antisymm
  · intro d hd
    by_cases hd0 : d = 0
    · simpa [hd0]
    · have hnormPos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hInvPos : 0 < ‖d‖⁻¹ := inv_pos.mpr hnormPos
      have hNormedMemFinite :
          (‖d‖⁻¹ : ℝ) • d ∈ ⋂ i ∈ u, Set.rayRecessionCone ℝ (C i) := by
        refine Set.mem_iInter₂.mpr ?_
        intro i hi
        have hdi : d ∈ Set.rayRecessionCone ℝ (C i) := (Set.mem_iInter₂.mp hd) i hi
        exact Set.smul_mem_rayRecessionCone hdi hInvPos.le
      have hNormedOnSphere : (‖d‖⁻¹ : ℝ) • d ∈ sphereOne := by
        have hnormNe : ‖d‖ ≠ 0 := ne_of_gt hnormPos
        have hmul : ‖d‖⁻¹ * ‖d‖ = 1 := inv_mul_cancel₀ hnormNe
        have hnormEq : ‖(‖d‖⁻¹ : ℝ) • d‖ = 1 := by
          calc
            ‖(‖d‖⁻¹ : ℝ) • d‖ = ‖(‖d‖⁻¹ : ℝ)‖ * ‖d‖ := by
              simpa using norm_smul (‖d‖⁻¹ : ℝ) d
            _ = ‖d‖⁻¹ * ‖d‖ := by simp
            _ = 1 := hmul
        simpa [sphereOne, Metric.sphere, dist_eq_norm] using hnormEq
      have hNormedMemInter :
          (‖d‖⁻¹ : ℝ) • d ∈ sphereOne ∩ (⋂ i ∈ u, Set.rayRecessionCone ℝ (C i)) :=
        ⟨hNormedOnSphere, hNormedMemFinite⟩
      have hFalse : False := by
        simpa [huEmpty] using hNormedMemInter
      exact False.elim hFalse
  · intro d hd
    have hd0 : d = 0 := by
      simpa [Set.mem_singleton_iff] using hd
    subst hd0
    refine Set.mem_iInter₂.mpr ?_
    intro i hi x hx t ht
    simpa using hx

/-- The global no-common-recession hypothesis already has a finite
restricted subfamily witness. This separates the compactness-on-directions reduction from the
later infeasibility/margin extraction. -/
private theorem exists_finset_no_common_recession
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x)) :
    ∃ u : Finset I,
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : ↑(u : Set I), ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i.1 (x + t • d) ≤ f i.1 x) := by
  classical
  let sphereOne : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  let K : Set (Fin n → ℝ) := sphereOne ∩ Set.rayRecessionCone ℝ C
  let D : I → Set (Fin n → ℝ) := fun i => recessionConeEReal (F := (Fin n → ℝ)) (f i)
  have hDclosed : ∀ i : I, IsClosed (D i) := by
    intro i
    simpa [D] using
      isClosed_recessionConeEReal
        (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i)
  have hKInterEmpty : K ∩ (⋂ i : I, D i) = (∅ : Set (Fin n → ℝ)) := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    intro d hd
    rcases hd with ⟨hdK, hdAll⟩
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hNormEq : ‖d‖ = 1 := by
        simpa [K, sphereOne, Metric.sphere, dist_eq_norm] using hdK.1
      have : (0 : ℝ) = 1 := by
        simpa [hd0] using hNormEq
      norm_num at this
    have hmono : ∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x := by
      intro i x t ht
      have hdRecE : d ∈ recessionConeEReal (F := (Fin n → ℝ)) (f i) := by
        simpa [D] using Set.mem_iInter.mp hdAll i
      rcases
          ERealFunction.exists_sublevel_eq_recessionConeEReal
            (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i) with
        ⟨α, hα_nonempty, hEq⟩
      have hdSub : d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f i x ≤ (α : EReal)} := by
        simpa [hEq] using hdRecE
      exact
        ERealFunction.ray_le_of_mem_recessionCone_sublevel
          (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i)
          (α := α) (hsub_nonempty := hα_nonempty) (hd := hdSub) x t ht
    exact hNoCommonRecession ⟨d, hd_ne, hdK.2, hmono⟩
  have hKcompact : IsCompact K := by
    simpa [K] using
      (isCompact_sphere (0 : Fin n → ℝ) (1 : ℝ)).inter_right
        (recessionCone_isClosed_of_closed (C := C) hCclosed)
  rcases hKcompact.elim_finite_subfamily_closed
      (t := D) hDclosed hKInterEmpty with ⟨u, huEmpty⟩
  refine ⟨u, ?_⟩
  intro hbad
  rcases hbad with ⟨d, hd_ne, hdC, hdmono⟩
  have hnormPos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hInvPos : 0 < ‖d‖⁻¹ := inv_pos.mpr hnormPos
  have hdNormedK : (‖d‖⁻¹ : ℝ) • d ∈ K := by
    refine ⟨?_, ?_⟩
    · have hnormNe : ‖d‖ ≠ 0 := ne_of_gt hnormPos
      have hmul : ‖d‖⁻¹ * ‖d‖ = 1 := inv_mul_cancel₀ hnormNe
      have hnormEq : ‖(‖d‖⁻¹ : ℝ) • d‖ = 1 := by
        calc
          ‖(‖d‖⁻¹ : ℝ) • d‖ = ‖(‖d‖⁻¹ : ℝ)‖ * ‖d‖ := by
            simpa using norm_smul (‖d‖⁻¹ : ℝ) d
          _ = ‖d‖⁻¹ * ‖d‖ := by simp
          _ = 1 := hmul
      simpa [K, sphereOne, Metric.sphere, dist_eq_norm] using hnormEq
    · exact Set.smul_mem_rayRecessionCone hdC hInvPos.le
  have hdNormedD : (‖d‖⁻¹ : ℝ) • d ∈ ⋂ i ∈ u, D i := by
    refine Set.mem_iInter₂.mpr ?_
    intro i hi
    have hdiRecE : d ∈ recessionConeEReal (F := (Fin n → ℝ)) (f i) := by
      refine (mem_recessionConeEReal_iff (F := (Fin n → ℝ)) (g := f i) (y := d)).2 ?_
      intro x hxdom
      have hle : f i (x + d) ≤ f i x := by
        simpa [one_smul] using hdmono ⟨i, hi⟩ x 1 (by norm_num)
      exact EReal.sub_nonpos.mpr hle
    rcases
        ERealFunction.exists_sublevel_eq_recessionConeEReal
          (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i) with
      ⟨α, _hα_nonempty, hEq⟩
    have hdiSub : d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f i x ≤ (α : EReal)} := by
      simpa [hEq] using hdiRecE
    have hdNormedSub :
        (‖d‖⁻¹ : ℝ) • d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f i x ≤ (α : EReal)} :=
      Set.smul_mem_rayRecessionCone hdiSub hInvPos.le
    simpa [D, hEq] using hdNormedSub
  have : False := by
    simpa [K, huEmpty] using (show (‖d‖⁻¹ : ℝ) • d ∈ K ∩ (⋂ i ∈ u, D i) from
      ⟨hdNormedK, hdNormedD⟩)
  exact this

/-- If the global primal system is infeasible, some finite
subsystem is already infeasible. This isolates the infinite-to-finite reduction from the
remaining finite-family analytic core. -/
private theorem exists_finset_infeasible
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal)) :
    ∃ t : Finset I,
      ¬ (⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}).Nonempty := by
  classical
  let Ci : I → Set (Fin n → ℝ) := fun i => C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}
  have hCi_closed : ∀ i : I, IsClosed (Ci i) := by
    intro i
    exact
      (closed_convex_inter_zeroSublevel
        C hCclosed hCconvex f hfProper hfClosed i).1
  have hCi_convex : ∀ i : I, Convex ℝ (Ci i) := by
    intro i
    exact
      (closed_convex_inter_zeroSublevel
        C hCclosed hCconvex f hfProper hfClosed i).2
  by_contra hNoFinite
  have hFiniteInterNonempty : ∀ t : Finset I, (⋂ i ∈ t, Ci i).Nonempty := by
    intro t
    by_contra ht
    exact hNoFinite ⟨t, ht⟩
  have hCi_nonempty : ∀ i : I, (Ci i).Nonempty := by
    intro i
    simpa [Ci] using hFiniteInterNonempty ({i} : Finset I)
  have hGlobalEmpty : (⋂ i : I, Ci i) = (∅ : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i0⟩ := not_isEmpty_iff.mp hInonempty
      have hxAll : ∀ i : I, x ∈ Ci i := by
        simpa [Set.mem_iInter] using hx
      have hxPrimal : x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal) := by
        refine ⟨(hxAll i0).1, ?_⟩
        intro i
        exact (hxAll i).2
      exact False.elim (hNotPrimal ⟨x, hxPrimal.1, hxPrimal.2⟩)
    · intro hx
      simp at hx
  have hCiNoCommon :
      (⋂ i : I, Set.rayRecessionCone ℝ (Ci i)) = ({0} : Set (Fin n → ℝ)) := by
    apply Set.Subset.antisymm
    · intro d hd
      by_cases hd0 : d = 0
      · simpa [hd0]
      · obtain ⟨i0⟩ := not_isEmpty_iff.mp hInonempty
        have hdCi : ∀ i : I, d ∈ Set.rayRecessionCone ℝ (Ci i) := by
          simpa [Set.mem_iInter] using hd
        have hdC : d ∈ Set.rayRecessionCone ℝ C := by
          have hCiInterNonempty :
              (C ∩ {x : Fin n → ℝ | f i0 x ≤ (0 : EReal)}).Nonempty := by
            simpa [Ci] using hCi_nonempty i0
          have hRecEq :
              Set.rayRecessionCone ℝ (Ci i0) =
                Set.rayRecessionCone ℝ C ∩
                  Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i0 x ≤ (0 : EReal)}) := by
            simpa [Ci] using
              (recessionCone_inter_eq
                hCclosed
                (sublevel_closed_convex_of_closedConvex (f := f i0) ⟨(hfProper i0).1,
      (lowerSemicontinuous_iff_isClosed_real_epigraph (f i0)).2 (hfClosed i0)⟩ 0).1
                hCconvex
                (sublevel_closed_convex_of_closedConvex (f := f i0) ⟨(hfProper i0).1,
      (lowerSemicontinuous_iff_isClosed_real_epigraph (f i0)).2 (hfClosed i0)⟩ 0).2
                hCiInterNonempty)
          have hdPair :
              d ∈ Set.rayRecessionCone ℝ C ∩
                Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i0 x ≤ (0 : EReal)}) := by
            simpa [hRecEq] using hdCi i0
          exact hdPair.1
        have hdSub :
            ∀ i : I, d ∈ Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i x ≤ (0 : EReal)}) := by
          intro i
          have hCiInterNonempty :
              (C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}).Nonempty := by
            simpa [Ci] using hCi_nonempty i
          have hRecEq :
              Set.rayRecessionCone ℝ (Ci i) =
                Set.rayRecessionCone ℝ C ∩
                  Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i x ≤ (0 : EReal)}) := by
            simpa [Ci] using
              (recessionCone_inter_eq
                hCclosed
                (sublevel_closed_convex_of_closedConvex (f := f i) ⟨(hfProper i).1,
      (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ 0).1
                hCconvex
                (sublevel_closed_convex_of_closedConvex (f := f i) ⟨(hfProper i).1,
      (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ 0).2
                hCiInterNonempty)
          have hdPair :
              d ∈ Set.rayRecessionCone ℝ C ∩
                Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i x ≤ (0 : EReal)}) := by
            simpa [hRecEq] using hdCi i
          exact hdPair.2
        exact False.elim
          (false_of_common_zeroSublevel_direction
            C f hfProper hfClosed hNoCommonRecession hd0 hdC hdSub
            (by
              intro i
              rcases hCi_nonempty i with ⟨x, hx⟩
              exact ⟨x, hx.2⟩))
    · intro d hd
      have hd0 : d = 0 := by
        simpa [Set.mem_singleton_iff] using hd
      subst hd0
      refine Set.mem_iInter.mpr ?_
      intro i
      intro x hx t ht
      simpa using hx
  rcases exists_finset_trivial_recession
      (C := Ci) hCi_closed hCiNoCommon with ⟨t0, ht0Rec⟩
  let K : Set (Fin n → ℝ) := ⋂ i ∈ t0, Ci i
  have hKnonempty : K.Nonempty := by
    simpa [K] using hFiniteInterNonempty t0
  have hKclosed : IsClosed K :=
    isClosed_finset_iInter
      (C := Ci) t0 (by intro i hi; exact hCi_closed i)
  have hKconvex : Convex ℝ K :=
    convex_finset_iInter
      (C := Ci) t0 (by intro i hi; exact hCi_convex i)
  have hRecFinite :
      Set.rayRecessionCone ℝ K = ({0} : Set (Fin n → ℝ)) := by
    calc
      Set.rayRecessionCone ℝ K = ⋂ i ∈ t0, Set.rayRecessionCone ℝ (Ci i) := by
        exact recessionCone_finset_iInter
          (C := Ci) t0
          (by intro i hi; exact hCi_closed i)
          (by intro i hi; exact hCi_convex i)
          (by simpa [K] using hKnonempty)
      _ = ({0} : Set (Fin n → ℝ)) := ht0Rec
  have hBoundedFinite : Bornology.IsBounded K := by
    exact
      (bounded_iff_recession_eq_zero
        (S := K)
        hKnonempty
        hKclosed
        hKconvex).2
        hRecFinite
  have hKcompact : IsCompact K := by
    exact (Metric.isCompact_iff_isClosed_bounded).2 ⟨hKclosed, hBoundedFinite⟩
  have hEmptyWithGlobal : K ∩ (⋂ i : I, Ci i) = (∅ : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · intro hx
      have : x ∈ (⋂ i : I, Ci i) := hx.2
      simpa [hGlobalEmpty] using this
    · intro hx
      simp at hx
  rcases hKcompact.elim_finite_subfamily_closed
      (t := Ci) hCi_closed hEmptyWithGlobal with ⟨u, huEmpty⟩
  have hUnionEmpty : ¬ (⋂ i ∈ t0 ∪ u, Ci i).Nonempty := by
    intro hne
    rcases hne with ⟨x, hx⟩
    have hxLeft : x ∈ K := by
      refine Set.mem_iInter₂.mpr ?_
      intro i hi
      exact Set.mem_iInter₂.mp hx i (by exact Finset.mem_union_left u hi)
    have hxRight : x ∈ ⋂ i ∈ u, Ci i := by
      refine Set.mem_iInter₂.mpr ?_
      intro i hi
      exact Set.mem_iInter₂.mp hx i (by exact Finset.mem_union_right t0 hi)
    have hxEmpty : x ∈ (∅ : Set (Fin n → ℝ)) := by
      have hxPair : x ∈ K ∩ ⋂ i ∈ u, Ci i := ⟨hxLeft, hxRight⟩
      simpa [K, huEmpty] using hxPair
    simpa using hxEmpty
  have hUnionRec :
      (⋂ i ∈ t0 ∪ u, Set.rayRecessionCone ℝ (Ci i)) = ({0} : Set (Fin n → ℝ)) := by
    apply Set.Subset.antisymm
    · intro d hd
      have hdT0 : d ∈ ⋂ i ∈ t0, Set.rayRecessionCone ℝ (Ci i) := by
        refine Set.mem_iInter₂.mpr ?_
        intro i hi
        exact Set.mem_iInter₂.mp hd i (by exact Finset.mem_union_left u hi)
      simpa [ht0Rec] using hdT0
    · intro d hd
      have hd0 : d = 0 := by
        simpa [Set.mem_singleton_iff] using hd
      subst hd0
      refine Set.mem_iInter₂.mpr ?_
      intro i hi x hx t ht
      simpa using hx
  exact hNoFinite ⟨t0 ∪ u, hUnionEmpty⟩

/-- A convex set containing zero and disjoint from the open negative orthant admits a nonzero
nonnegative support normal at zero. -/
private theorem exists_nonneg_support_at_zero
    {m : ℕ}
    (U : Set (Fin m → ℝ))
    (hUconv : Convex ℝ U)
    (hzeroMemU : (fun _ : Fin m => (0 : ℝ)) ∈ U)
    (hUO_disjoint : Disjoint U {o : Fin m → ℝ | ∀ j : Fin m, o j < 0}) :
    ∃ lam : Fin m → ℝ,
      (∀ j : Fin m, 0 ≤ lam j) ∧
        lam ≠ 0 ∧
          (∀ u : Fin m → ℝ, u ∈ U → 0 ≤ ∑ j : Fin m, lam j * u j) := by
  let O : Set (Fin m → ℝ) := {o : Fin m → ℝ | ∀ j : Fin m, o j < 0}
  have hO_nonempty_convex : O.Nonempty ∧ Convex ℝ O := by
    simpa [O] using nonempty_convex_openNegativeOrthant (Fin m)
  have hUO_disjoint_intrinsic :
      Disjoint (intrinsicInterior ℝ U) (intrinsicInterior ℝ O) := by
    simpa [O] using hUO_disjoint.mono intrinsicInterior_subset intrinsicInterior_subset
  have hsepExists : ∃ H : Set (Fin m → ℝ), HyperplaneSeparatesProperly m H U O := by
    exact (exists_hyperplaneSeparatesProperly_iff_disjoint_intrinsicInterior
      (n := m) (C₁ := U) (C₂ := O)
      ⟨fun _ : Fin m => (0 : ℝ), hzeroMemU⟩ hO_nonempty_convex.1 hUconv hO_nonempty_convex.2).2
      hUO_disjoint_intrinsic
  rcases hsepExists with ⟨H, hHsep⟩
  rcases hyperplaneSeparatesProperly_oriented m H U O hHsep with
    ⟨b, β, hb_ne_zero, _hHdef, hU_lower, hO_upper, _hNotBothInH⟩
  have hb_nonneg : ∀ j : Fin m, 0 ≤ b j :=
    nonneg_coefficients_of_le_on_openNegativeOrthant b β hO_upper
  have hβ_nonneg : 0 ≤ β :=
    nonneg_bound_of_le_on_openNegativeOrthant b β hO_upper hb_ne_zero
      hb_nonneg
  have hβ_nonpos : β ≤ 0 := by
    simpa [dotProduct] using hU_lower (fun _ : Fin m => (0 : ℝ)) hzeroMemU
  have hβ_eq : β = 0 := le_antisymm hβ_nonpos hβ_nonneg
  refine ⟨b, hb_nonneg, hb_ne_zero, ?_⟩
  intro u huU
  have hβ_le : β ≤ u ⬝ᵥ b := hU_lower u huU
  have hdot_nonneg : 0 ≤ u ⬝ᵥ b := by
    simpa [hβ_eq] using hβ_le
  simpa [dotProduct, mul_comm, mul_left_comm, mul_assoc] using hdot_nonneg

/-- If the intersections of the base set with the nonpositive sublevels have trivial
common recession cone, no nonzero recession direction of the base set can make every
function in the finite family nonincreasing along all rays. -/
private theorem no_common_recession_of_trivial_finset_cone
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (t : Finset I)
    (hRecZero :
      (⋂ i ∈ t, Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)})) =
        ({0} : Set (Fin n → ℝ))) :
    ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
      (∀ i : ↑(t : Set I), ∀ x : Fin n → ℝ, ∀ s : ℝ, 0 ≤ s → f i.1 (x + s • d) ≤ f i.1 x) := by
  intro hbad
  rcases hbad with ⟨d, hd_ne, hdC, hdmono⟩
  have hdFinite :
      d ∈ ⋂ i ∈ t, Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}) := by
    refine Set.mem_iInter₂.mpr ?_
    intro i hi
    have hSub : d ∈ Set.rayRecessionCone ℝ (realSublevelSet (f i) 0) :=
      Function.mem_rayRecessionCone_sublevel_of_antitone
        (Function.ray_antitone_iff_forward_le.mpr (hdmono ⟨i, hi⟩))
    rw [Set.mem_rayRecessionCone_iff]
    intro x hx s hs
    exact ⟨Set.mem_rayRecessionCone_iff.mp hdC hx.1 s hs,
      Set.mem_rayRecessionCone_iff.mp hSub hx.2 s hs⟩
  have hdZero : d ∈ ({0} : Set (Fin n → ℝ)) := by
    simpa [hRecZero] using hdFinite
  have hd0 : d = 0 := by
    simpa [Set.mem_singleton_iff] using hdZero
  exact hd_ne hd0

/-- Under the finite restricted no-common-recession package, failure
of the zero-level finite primal system forces a positive common level `ε` whose shifted
finite system is already infeasible. -/
private theorem exists_pos_infeasible_shift
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (t : Finset I)
    (htNonempty : t.Nonempty)
    (hNoCommonRestricted :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : ↑(t : Set I), ∀ x : Fin n → ℝ, ∀ s : ℝ, 0 ≤ s → f i.1 (x + s • d) ≤ f i.1 x))
    (htNotPrimal :
      ¬ (⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}).Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ (⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (ε : EReal)}).Nonempty := by
  classical
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let K : ℕ → Set (Fin n → ℝ) :=
    fun k => ⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}
  by_contra hNoGap
  push_neg at hNoGap
  have hpos : ∀ k, 0 < eps k := by
    intro k
    have hk : 0 < (k : ℝ) + 1 := by linarith
    simpa [eps] using (one_div_pos.mpr hk)
  have hKnonempty : ∀ k, (K k).Nonempty := by
    intro k
    exact hNoGap (eps k) (hpos k)
  have hKclosed : ∀ k, IsClosed (K k) := by
    intro k
    refine isClosed_finset_iInter
      (C := fun i => C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}) t ?_
    intro i hi
    exact hCclosed.inter
      (sublevel_closed_convex_of_closedConvex (f := f i)
        ⟨(hfProper i).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ (eps k)).1
  have hKconvex : ∀ k, Convex ℝ (K k) := by
    intro k
    refine convex_finset_iInter
      (C := fun i => C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}) t ?_
    intro i hi
    exact hCconvex.inter
      (sublevel_closed_convex_of_closedConvex (f := f i)
        ⟨(hfProper i).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ (eps k)).2
  have hKrecZero : ∀ k, Set.rayRecessionCone ℝ (K k) = ({0} : Set (Fin n → ℝ)) := by
    intro k
    have hRecEq :
        Set.rayRecessionCone ℝ (K k) =
          ⋂ i ∈ t, Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}) := by
      exact recessionCone_finset_iInter
        (C := fun i => C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}) t
        (by
          intro i hi
          exact hCclosed.inter
            (sublevel_closed_convex_of_closedConvex (f := f i)
              ⟨(hfProper i).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ (eps k)).1)
        (by
          intro i hi
          exact hCconvex.inter
            (sublevel_closed_convex_of_closedConvex (f := f i)
              ⟨(hfProper i).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩ (eps k)).2)
        (hKnonempty k)
    apply Set.Subset.antisymm
    · intro d hd
      by_cases hd0 : d = 0
      · simpa [hd0]
      · have hdAll :
            ∀ i ∈ t, d ∈ Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}) := by
          have hd' : d ∈ ⋂ i ∈ t, Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (eps k : EReal)}) := by
            simpa [hRecEq] using hd
          intro i hi
          exact Set.mem_iInter₂.mp hd' i hi
        obtain ⟨i0, hi0⟩ := htNonempty
        have hKi0_nonempty :
            (C ∩ {x : Fin n → ℝ | f i0 x ≤ (eps k : EReal)}).Nonempty := by
          rcases hKnonempty k with ⟨x, hx⟩
          exact ⟨x, Set.mem_iInter₂.mp hx i0 hi0⟩
        have hdC :
            d ∈ Set.rayRecessionCone ℝ C := by
          have hRecEq_i0 :
              Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i0 x ≤ (eps k : EReal)}) =
                Set.rayRecessionCone ℝ C ∩
                  Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i0 x ≤ (eps k : EReal)}) := by
            simpa using
              (recessionCone_inter_eq
                hCclosed
                (sublevel_closed_convex_of_closedConvex (f := f i0)
                  ⟨(hfProper i0).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i0)).2 (hfClosed i0)⟩ (eps k)).1
                hCconvex
                (sublevel_closed_convex_of_closedConvex (f := f i0)
                  ⟨(hfProper i0).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i0)).2 (hfClosed i0)⟩ (eps k)).2
                hKi0_nonempty)
          have hdPair :
              d ∈ Set.rayRecessionCone ℝ C ∩
                Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i0 x ≤ (eps k : EReal)}) := by
            simpa [hRecEq_i0] using hdAll i0 hi0
          exact hdPair.1
        have hdSub :
            ∀ i : ↑(t : Set I),
              d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | f i.1 x ≤ (eps k : EReal)} := by
          intro i
          have hCi_nonempty :
              (C ∩ {x : Fin n → ℝ | f i.1 x ≤ (eps k : EReal)}).Nonempty := by
            rcases hKnonempty k with ⟨x, hx⟩
            exact ⟨x, Set.mem_iInter₂.mp hx i.1 i.2⟩
          have hRecEq_i :
              Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i.1 x ≤ (eps k : EReal)}) =
                Set.rayRecessionCone ℝ C ∩
                  Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i.1 x ≤ (eps k : EReal)}) := by
            simpa using
              (recessionCone_inter_eq
                hCclosed
                (sublevel_closed_convex_of_closedConvex (f := f i.1)
                  ⟨(hfProper i.1).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i.1)).2 (hfClosed i.1)⟩ (eps k)).1
                hCconvex
                (sublevel_closed_convex_of_closedConvex (f := f i.1)
                  ⟨(hfProper i.1).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i.1)).2 (hfClosed i.1)⟩ (eps k)).2
                hCi_nonempty)
          have hdPair :
              d ∈ Set.rayRecessionCone ℝ C ∩
                Set.rayRecessionCone ℝ ({x : Fin n → ℝ | f i.1 x ≤ (eps k : EReal)}) := by
            simpa [hRecEq_i] using hdAll i.1 i.2
          exact hdPair.2
        have hsub_nonempty_eps :
            ∀ i : ↑(t : Set I),
              ({x : Fin n → ℝ | f i.1 x ≤ (eps k : EReal)} : Set (Fin n → ℝ)).Nonempty := by
          intro i
          rcases hKnonempty k with ⟨x, hx⟩
          exact ⟨x, (Set.mem_iInter₂.mp hx i.1 i.2).2⟩
        exact False.elim
          (false_of_common_sublevel_direction
            (C := C) (f := fun i : ↑(t : Set I) => f i.1)
            (hfProper := by intro i; exact hfProper i.1)
            (hfClosed := by intro i; exact hfClosed i.1)
            (hNoCommonRecession := hNoCommonRestricted)
            (α := eps k) hd0 hdC hdSub hsub_nonempty_eps)
    · intro d hd
      have hd0 : d = 0 := by
        simpa [Set.mem_singleton_iff] using hd
      subst hd0
      change (0 : Fin n → ℝ) ∈ Set.rayRecessionCone ℝ (K k)
      intro x hx s hs
      simpa using hx
  have hKbounded : ∀ k, Bornology.IsBounded (K k) := by
    intro k
    exact
      (bounded_iff_recession_eq_zero
        (S := K k) (hKnonempty k) (hKclosed k) (hKconvex k)).2
        (hKrecZero k)
  have hKcompact0 : IsCompact (K 0) := by
    exact Metric.isCompact_of_isClosed_isBounded (hKclosed 0) (hKbounded 0)
  have hmono : ∀ k, K (k + 1) ⊆ K k := by
    intro k x hx
    have hle : eps (k + 1) ≤ eps k := by
      dsimp [eps]
      have hk : 0 < (k : ℝ) + 1 := by linarith
      have hk' : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + 1 := by linarith
      have hle' :
          1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le hk hk'
      simpa [one_div, Nat.cast_add, Nat.cast_one, add_assoc] using hle'
    refine Set.mem_iInter₂.mpr ?_
    intro i hi
    have hx' : x ∈ C ∩ {x : Fin n → ℝ | f i x ≤ (eps (k + 1) : EReal)} :=
      Set.mem_iInter₂.mp hx i hi
    refine ⟨hx'.1, ?_⟩
    have hxle : f i x ≤ (eps (k + 1) : EReal) := by
      simpa using hx'.2
    exact le_trans hxle (by exact_mod_cast hle)
  have hinter : (⋂ k, K k).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hmono hKnonempty
      hKcompact0 hKclosed
  rcases hinter with ⟨x, hxAll⟩
  have hxZero :
      x ∈ ⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)} := by
    refine Set.mem_iInter₂.mpr ?_
    intro i hi
    have hx0 : x ∈ K 0 := Set.mem_iInter.mp hxAll 0
    have hUpper : ∀ k, f i x ≤ (eps k : EReal) := by
      intro k
      have hxk : x ∈ K k := Set.mem_iInter.mp hxAll k
      exact (Set.mem_iInter₂.mp hxk i hi).2
    have hfi_neBot : f i x ≠ (⊥ : EReal) := (hfProper i).2.2 x (by simp)
    have hfi_neTop : f i x ≠ (⊤ : EReal) := by
      intro hTop
      have : (⊤ : EReal) ≤ (eps 0 : EReal) := by simpa [hTop] using hUpper 0
      simpa using this
    have hUpperReal : ∀ k, (f i x).toReal ≤ eps k := by
      intro k
      have hUpperE :
          (((f i x).toReal : ℝ) : EReal) ≤ ((eps k : ℝ) : EReal) := by
        simpa [EReal.coe_toReal hfi_neTop hfi_neBot] using hUpper k
      exact_mod_cast hUpperE
    have htoReal_le0 : (f i x).toReal ≤ 0 := by
      have hlim :
          Filter.Tendsto eps Filter.atTop (nhds (0 : ℝ)) := by
        simpa [eps] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop
              (nhds (0 : ℝ)))
      exact
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim
          (Filter.Eventually.of_forall hUpperReal)
    refine ⟨(Set.mem_iInter₂.mp hx0 i hi).1, ?_⟩
    change f i x ≤ (0 : EReal)
    rw [← EReal.coe_toReal hfi_neTop hfi_neBot]
    exact_mod_cast htoReal_le0
  exact htNotPrimal ⟨x, hxZero⟩

/-- Under the finite restricted no-common-recession package, failure
of the zero-level finite primal system forces a positive common level `ε` whose shifted
finite system is already infeasible. -/
private theorem exists_pos_infeasible_shift_of_trivial_cone
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (t : Finset I)
    (htNonempty : t.Nonempty)
    (hRecZero :
      (⋂ i ∈ t, Set.rayRecessionCone ℝ (C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)})) =
        ({0} : Set (Fin n → ℝ)))
    (htNotPrimal :
      ¬ (⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (0 : EReal)}).Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ (⋂ i ∈ t, C ∩ {x : Fin n → ℝ | f i x ≤ (ε : EReal)}).Nonempty := by
  have hNoCommonRestricted :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : ↑(t : Set I), ∀ x : Fin n → ℝ, ∀ s : ℝ, 0 ≤ s → f i.1 (x + s • d) ≤ f i.1 x) :=
    no_common_recession_of_trivial_finset_cone
      C f t hRecZero
  exact
    exists_pos_infeasible_shift
      C hCclosed hCconvex f hfProper hfClosed t htNonempty hNoCommonRestricted htNotPrimal

/-- The finite real upper hull of a finite family of proper convex
functions over a convex set `C` is convex. -/
private theorem convex_realUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (hCconvex : Convex ℝ C)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j)) :
    Convex ℝ
      {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)} := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨x, hxC, hxUpper⟩
  rcases hv with ⟨y, hyC, hyUpper⟩
  refine ⟨a • x + b • y, hCconvex hxC hyC ha hb hab, ?_⟩
  intro j
  have hconvEpi :
      Convex ℝ (epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j)) := by
    simpa using convex_epigraph_of_convexFunctionOn (f := g j) (hf := (hgProper j).1)
  have hxEpi :
      (x, u j) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j) := by
    exact ⟨by trivial, hxUpper j⟩
  have hyEpi :
      (y, v j) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j) := by
    exact ⟨by trivial, hyUpper j⟩
  have hcomb :
      a • (x, u j) + b • (y, v j) ∈
        epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j) :=
    hconvEpi hxEpi hyEpi ha hb hab
  have hineq :
      g j (a • x + b • y) ≤ ((a * u j + b * v j : ℝ) : EReal) := by
    simpa [epigraph, smul_eq_mul] using hcomb.2
  simpa [smul_eq_mul] using hineq

/-- The finite real upper hull is upward-closed under coordinatewise
order. -/
private theorem mem_realUpperImage_of_le
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    {u v : Fin m → ℝ}
    (hu :
      u ∈ {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)})
    (huv : ∀ j : Fin m, u j ≤ v j) :
    v ∈ {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)} := by
  rcases hu with ⟨x, hxC, hxUpper⟩
  refine ⟨x, hxC, ?_⟩
  intro j
  exact le_trans (hxUpper j) (by exact_mod_cast huv j)

/-- If the zero-level finite primal system is infeasible, then the
origin is not contained in the corresponding finite real upper hull. -/
private theorem zero_not_mem_realUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (hNotFeasible :
      ¬ (⋂ j : Fin m, C ∩ {x : Fin n → ℝ | g j x ≤ (0 : EReal)}).Nonempty) :
    (fun _ : Fin m => (0 : ℝ)) ∉
      {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)} := by
  intro hzeroMem
  rcases hzeroMem with ⟨x, hxC, hxUpper⟩
  apply hNotFeasible
  refine ⟨x, Set.mem_iInter.mpr ?_⟩
  intro j
  exact ⟨hxC, by simpa using hxUpper j⟩

/-- Every positive common real shift that is feasible for a finite
family yields the corresponding constant vector in the finite real upper hull. -/
private theorem const_mem_realUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (hm : 0 < m)
    (hAllShiftedFeasible :
      ∀ ε : ℝ, 0 < ε →
        (⋂ j : Fin m, C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}).Nonempty) :
    ∀ ε : ℝ, 0 < ε →
      (fun _ : Fin m => ε) ∈
        {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)} := by
  intro ε hε
  rcases hAllShiftedFeasible ε hε with ⟨x, hx⟩
  let j0 : Fin m := ⟨0, hm⟩
  refine ⟨x, ?_, ?_⟩
  · exact (Set.mem_iInter.mp hx j0).1
  · intro j
    simpa using (Set.mem_iInter.mp hx j).2

/-- If every positive common shift is feasible for a finite family,
then the origin lies in the closure of the associated finite real upper hull. -/
private theorem zero_mem_closure_realUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (hm : 0 < m)
    (hAllShiftedFeasible :
      ∀ ε : ℝ, 0 < ε →
        (⋂ j : Fin m, C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}).Nonempty) :
    (fun _ : Fin m => (0 : ℝ)) ∈
      closure {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)} := by
  let U : Set (Fin m → ℝ) :=
    {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)}
  let constVec : ℝ → Fin m → ℝ := fun ε _ => ε
  have hconstMem : ∀ ε : ℝ, 0 < ε → constVec ε ∈ U := by
    intro ε hε
    simpa [U, constVec] using
      const_mem_realUpperImage
        C g hm hAllShiftedFeasible ε hε
  have himageSubset : constVec '' Set.Ioi (0 : ℝ) ⊆ U := by
    intro u hu
    rcases hu with ⟨ε, hε, rfl⟩
    exact hconstMem ε hε
  have hcontConst : Continuous constVec := by
    refine continuous_pi ?_
    intro j
    exact continuous_id
  have hzeroClosureIoi : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    simpa [closure_Ioi]
  have hzeroMemImageClosure : constVec 0 ∈ closure (constVec '' Set.Ioi (0 : ℝ)) := by
    have himageClosure :
        constVec '' closure (Set.Ioi (0 : ℝ)) ⊆ closure (constVec '' Set.Ioi (0 : ℝ)) :=
      image_closure_subset_closure_image (f := constVec) (s := Set.Ioi (0 : ℝ)) hcontConst
    exact himageClosure ⟨0, hzeroClosureIoi, rfl⟩
  have hclosureSubset : closure (constVec '' Set.Ioi (0 : ℝ)) ⊆ closure U :=
    closure_mono himageSubset
  have hzeroInClosureU : constVec 0 ∈ closure U := hclosureSubset hzeroMemImageClosure
  simpa [U, constVec] using hzeroInClosureU

/-- The translated finite real upper hull at level `ε`
is convex. -/
private theorem convex_shiftedRealUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (hCconvex : Convex ℝ C)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (ε : ℝ) :
    Convex ℝ
      {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ ((u j + ε : ℝ) : EReal)} := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨x, hxC, hxUpper⟩
  rcases hv with ⟨y, hyC, hyUpper⟩
  refine ⟨a • x + b • y, hCconvex hxC hyC ha hb hab, ?_⟩
  intro j
  have hconvEpi :
      Convex ℝ (epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j)) := by
    simpa using convex_epigraph_of_convexFunctionOn (f := g j) (hf := (hgProper j).1)
  have hxEpi :
      (x, u j + ε) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j) := by
    exact ⟨by trivial, hxUpper j⟩
  have hyEpi :
      (y, v j + ε) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j) := by
    exact ⟨by trivial, hyUpper j⟩
  have hcomb :
      a • (x, u j + ε) + b • (y, v j + ε) ∈
        epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g j) :=
    hconvEpi hxEpi hyEpi ha hb hab
  have hineq :
      g j (a • x + b • y) ≤
        ((a * (u j + ε) + b * (v j + ε) : ℝ) : EReal) := by
    simpa [epigraph, smul_eq_mul] using hcomb.2
  have hrewrite :
      a * (u j + ε) + b * (v j + ε) = a * u j + b * v j + ε := by
    calc
      a * (u j + ε) + b * (v j + ε) = a * u j + b * v j + (a + b) * ε := by ring
      _ = a * u j + b * v j + ε := by rw [hab]; ring
  have htarget :
      ((a * u j + b * v j + ε : ℝ) : EReal) =
        (((a • u + b • v) j + ε : ℝ) : EReal) := by
    simp [smul_eq_mul, add_comm, add_left_comm, add_assoc]
  calc
    g j (a • x + b • y) ≤ ((a * (u j + ε) + b * (v j + ε) : ℝ) : EReal) := hineq
    _ = ((a * u j + b * v j + ε : ℝ) : EReal) := by rw [hrewrite]
    _ = (((a • u + b • v) j + ε : ℝ) : EReal) := htarget

/-- The translated finite real upper hull at level `ε`
is upward-closed under coordinatewise order. -/
private theorem mem_shiftedRealUpperImage_of_le
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (ε : ℝ)
    {u v : Fin m → ℝ}
    (hu :
      u ∈ {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ ((u j + ε : ℝ) : EReal)})
    (huv : ∀ j : Fin m, u j ≤ v j) :
    v ∈ {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ ((u j + ε : ℝ) : EReal)} := by
  rcases hu with ⟨x, hxC, hxUpper⟩
  refine ⟨x, hxC, ?_⟩
  intro j
  have huv' : u j + ε ≤ v j + ε := by
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right (huv j) ε
  exact le_trans (hxUpper j) (by exact_mod_cast huv')

/-- A witness to the unshifted finite upper hull yields a
witness to the translated upper hull at level `ε`. -/
private theorem shiftedRealUpperImage_nonempty
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (ε : ℝ)
    (hUpperHullNonempty :
      {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)}.Nonempty) :
    ({u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ ((u j + ε : ℝ) : EReal)} : Set (Fin m → ℝ)).Nonempty := by
  rcases hUpperHullNonempty with ⟨u, x, hxC, hxUpper⟩
  refine ⟨fun j => u j - ε, x, hxC, ?_⟩
  intro j
  simpa using hxUpper j

/-- Infeasibility of the common shifted system means the origin
does not belong to the translated finite upper hull. -/
private theorem zero_not_mem_shiftedRealUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin m → (Fin n → ℝ) → EReal)
    (ε : ℝ)
    (hShiftGap :
      ¬ (⋂ j : Fin m, C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}).Nonempty) :
    (fun _ : Fin m => (0 : ℝ)) ∉
      {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ ((u j + ε : ℝ) : EReal)} := by
  intro hzeroMem
  rcases hzeroMem with ⟨x, hxC, hxUpper⟩
  apply hShiftGap
  refine ⟨x, Set.mem_iInter.mpr ?_⟩
  intro j
  exact ⟨hxC, by simpa using hxUpper j⟩

/-- If an upper-closed convex set `U` is nonempty and its closure
does not contain the origin, then a strictly positive nonnegative support functional exists
on `U`. -/
private theorem exists_pos_support_of_zero_not_mem_closure
    {m : ℕ}
    (U : Set (Fin m → ℝ))
    (hUconv : Convex ℝ U)
    (hUne : U.Nonempty)
    (hUupper : ∀ {u v : Fin m → ℝ}, u ∈ U → (∀ j : Fin m, u j ≤ v j) → v ∈ U)
    (hzeroNotMemClosureU : (fun _ : Fin m => (0 : ℝ)) ∉ closure U) :
    ∃ lam : Fin m → ℝ, ∃ δ : ℝ,
      (∀ j : Fin m, 0 ≤ lam j) ∧
        lam ≠ 0 ∧
          0 < δ ∧
            (∀ u : Fin m → ℝ, u ∈ U → δ ≤ u ⬝ᵥ lam) := by
  have hClosureNonempty : (closure U).Nonempty := hUne.mono subset_closure
  have hClosureConv : Convex ℝ (closure U) := hUconv.closure
  rcases
      exists_strict_dotProduct_separator_of_notMem
        (n := m) (K := closure U) hClosureNonempty isClosed_closure hClosureConv
        hzeroNotMemClosureU with
    ⟨b, β, hb_ne_zero, hClosureLe, hβlt0⟩
  let lam : Fin m → ℝ := -b
  let δ : ℝ := -β
  have hδpos : 0 < δ := by
    have hβlt0' : β < 0 := by
      simpa using hβlt0
    simpa [δ] using neg_pos.mpr hβlt0'
  have hlam_nonneg : ∀ j : Fin m, 0 ≤ lam j := by
    rcases hUne with ⟨u0, hu0⟩
    intro j
    by_contra hjneg
    have hbpos : 0 < b j := by
      have : lam j < 0 := lt_of_not_ge hjneg
      simpa [lam] using neg_pos.mpr this
    let t : ℝ := (β - u0 ⬝ᵥ b + 1) / b j
    let ej : Fin m → ℝ := Pi.single j (1 : ℝ)
    have hu0Leβ : u0 ⬝ᵥ b ≤ β := hClosureLe u0 (subset_closure hu0)
    have htpos : 0 < t := by
      have hnum : 0 < β - u0 ⬝ᵥ b + 1 := by
        linarith
      exact div_pos hnum hbpos
    let v : Fin m → ℝ := u0 + t • ej
    have hv_mem : v ∈ U := by
      refine hUupper hu0 ?_
      intro i
      by_cases hij : i = j
      · subst hij
        simp [v, ej, t, htpos.le]
      · simp [v, ej, hij]
    have hvLe : v ⬝ᵥ b ≤ β := hClosureLe v (subset_closure hv_mem)
    have hvdot :
        v ⬝ᵥ b = u0 ⬝ᵥ b + t * b j := by
      calc
        v ⬝ᵥ b = ∑ x : Fin m, (u0 x + t * ej x) * b x := by
          simp [v, dotProduct]
        _ = ∑ x : Fin m, (u0 x * b x + (t * ej x) * b x) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          ring
        _ = (∑ x : Fin m, u0 x * b x) + ∑ x : Fin m, (t * ej x) * b x := by
          rw [Finset.sum_add_distrib]
        _ = u0 ⬝ᵥ b + t * b j := by
          have hsum_ej : ∑ x : Fin m, (t * ej x) * b x = t * b j := by
            calc
              ∑ x : Fin m, (t * ej x) * b x
                  = ∑ x : Fin m, if x = j then t * b j else 0 := by
                      refine Finset.sum_congr rfl ?_
                      intro x hx
                      by_cases hxj : x = j
                      · subst hxj
                        simp [ej]
                      · simp [ej, hxj]
              _ = t * b j := by simp
          have hsum_ej' : ∑ x : Fin m, b x * (t * ej x) = t * b j := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_ej
          simp [dotProduct, hsum_ej', mul_comm, mul_left_comm, mul_assoc]
    have htbj : t * b j = β - u0 ⬝ᵥ b + 1 := by
      have hbjnz : b j ≠ 0 := ne_of_gt hbpos
      calc
        t * b j = ((β - u0 ⬝ᵥ b + 1) / b j) * b j := by simp [t]
        _ = β - u0 ⬝ᵥ b + 1 := by field_simp [hbjnz]
    have : β + 1 ≤ β := by
      linarith [hvLe]
    linarith
  refine ⟨lam, δ, hlam_nonneg, ?_, hδpos, ?_⟩
  · simpa [lam] using neg_ne_zero.mpr hb_ne_zero
  · intro u huU
    have huLe : u ⬝ᵥ b ≤ β := hClosureLe u (subset_closure huU)
    have : -β ≤ -(u ⬝ᵥ b) := neg_le_neg huLe
    simpa [lam, δ, dotProduct_neg] using this

/-- If the finite real upper hull is empty, Helly yields a sparse
subfamily whose every point in `C` forces some coordinate to be `⊤`; taking unit weights then
gives an immediate positive-margin certificate. -/
private theorem sparseMargin_of_empty_realUpperImage
    {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (hCconvex : Convex ℝ C)
    (g : Fin m → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (hm : 0 < m)
    (hUempty :
      {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)} = ∅) :
    ∃ p : ℕ, p ≤ n + 1 ∧
      ∃ idx : Fin p → Fin m, Function.Injective idx ∧ ∃ w : Fin p → ℝ,
        (∀ j : Fin p, 0 ≤ w j) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                ∑ j : Fin p, ((w j : ℝ) : EReal) * g (idx j) x := by
  classical
  let U : Set (Fin m → ℝ) :=
    {u : Fin m → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin m, g j x ≤ (u j : EReal)}
  let D : Fin m → Set (Fin n → ℝ) :=
    fun j => C ∩ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (g j)
  have hDconvex : ∀ j : Fin m, Convex ℝ (D j) := by
    intro j
    exact hCconvex.inter
      (effectiveDomain_convex
        (S := (Set.univ : Set (Fin n → ℝ))) (f := g j) (hgProper j).1)
  have hDempty : ¬ (⋂ j : Fin m, D j).Nonempty := by
    intro hDnonempty
    rcases hDnonempty with ⟨x, hx⟩
    let j0 : Fin m := ⟨0, hm⟩
    have hxC : x ∈ C := (Set.mem_iInter.mp hx j0).1
    let u : Fin m → ℝ := fun j => (g j x).toReal
    have hu_mem : u ∈ U := by
      refine ⟨x, hxC, ?_⟩
      intro j
      have hxj : x ∈ D j := Set.mem_iInter.mp hx j
      have hgj_neTop : g j x ≠ (⊤ : EReal) :=
        mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ)))
          (f := g j) hxj.2
      have hgj_neBot : g j x ≠ (⊥ : EReal) := (hgProper j).2.2 x (by simp)
      have hEq : (((g j x).toReal : ℝ) : EReal) = g j x := by
        simpa using (EReal.coe_toReal hgj_neTop hgj_neBot)
      simpa [u, hEq]
    have : u ∈ (∅ : Set (Fin m → ℝ)) := by simpa [U, hUempty] using hu_mem
    simpa using this
  have hSmall :
      ∃ s : Finset (Fin m), s.card ≤ n + 1 ∧ ¬ (⋂ j ∈ s, D j).Nonempty := by
    by_cases hExists :
        ∃ s : Finset (Fin m), s.card ≤ n + 1 ∧ ¬ (⋂ j ∈ s, D j).Nonempty
    · exact hExists
    · exfalso
      have hAllSmall :
          ∀ s : Finset (Fin m), s.card ≤ Module.finrank ℝ (Fin n → ℝ) + 1 →
            (⋂ j ∈ s, D j).Nonempty := by
        intro s hs
        by_contra hsEmpty
        exact hExists ⟨s, by simpa [Module.finrank_fin_fun] using hs, hsEmpty⟩
      have hAll :
          (⋂ j : Fin m, D j).Nonempty := by
        have hHelly :=
          Convex.helly_theorem' (𝕜 := ℝ) (E := Fin n → ℝ)
            (F := D) (s := (Finset.univ : Finset (Fin m)))
            (by
              intro j hj
              exact hDconvex j)
            (by
              intro s hs hcard
              exact hAllSmall s (by simpa [Module.finrank_fin_fun] using hcard))
        simpa using hHelly
      exact hDempty hAll
  rcases hSmall with ⟨s, hs_card, hsEmpty⟩
  let p : ℕ := s.card
  have hp_pos : 0 < p := by
    by_contra hp
    have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (by simpa [p] using hp0)
    have hne : (⋂ j ∈ s, D j).Nonempty := by
      simpa [hs0]
    exact hsEmpty hne
  let e : s ≃ Fin p := Finset.equivFin s
  let idx : Fin p → Fin m := fun j => (e.symm j : Fin m)
  have hidx : Function.Injective idx := by
    intro j1 j2 hEq
    apply e.symm.injective
    exact Subtype.ext hEq
  refine ⟨p, ?_, idx, hidx, (fun _ => (1 : ℝ)), ?_, 1, by norm_num, ?_⟩
  · simpa [p] using hs_card
  · intro j
    norm_num
  · intro x hxC
    have hsEmpty' : ¬ (⋂ j : Fin p, D (idx j)).Nonempty := by
      intro hne
      apply hsEmpty
      rcases hne with ⟨y, hy⟩
      refine ⟨y, Set.mem_iInter₂.mpr ?_⟩
      intro j hj
      let jj : Fin p := e ⟨j, hj⟩
      have hyj : y ∈ D (idx jj) := Set.mem_iInter.mp hy jj
      simpa [idx, jj] using hyj
    have hnotAll : ¬ ∀ j : Fin p, x ∈ D (idx j) := by
      intro hall
      exact hsEmpty' ⟨x, Set.mem_iInter.mpr hall⟩
    rcases not_forall.mp hnotAll with ⟨j0, hj0⟩
    have hxNotDom : x ∉ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (g (idx j0)) := by
      intro hxDom
      exact hj0 ⟨hxC, hxDom⟩
    have htop : g (idx j0) x = (⊤ : EReal) :=
      not_mem_effectiveDomain_univ_imp_eq_top (f := g (idx j0)) hxNotDom
    let term : Fin p → EReal := fun j => (((1 : ℝ) : EReal) * g (idx j) x)
    have htermTop : term j0 = (⊤ : EReal) := by
      simp [term, htop]
    have htermNeBot : ∀ j : Fin p, term j ≠ (⊥ : EReal) := by
      intro j
      have hgj_neBot : g (idx j) x ≠ (⊥ : EReal) := (hgProper (idx j)).2.2 x (by simp)
      simpa [term] using hgj_neBot
    have hrestNeBot :
        Finset.sum (Finset.univ.erase j0) term ≠ (⊥ : EReal) := by
      intro hbot
      rcases (WithBot.sum_eq_bot_iff (s := Finset.univ.erase j0) (f := term)).1 hbot with
        ⟨j, hjmem, hjbot⟩
      exact htermNeBot j hjbot
    have hsumTop : (∑ j : Fin p, term j) = (⊤ : EReal) := by
      calc
        (∑ j : Fin p, term j) = Finset.sum (Finset.univ.erase j0) term + term j0 := by
          simpa using
            (Finset.sum_erase_add (s := Finset.univ) (f := term)
              (a := j0) (by simp)).symm
        _ = (⊤ : EReal) := by
          simp [htermTop, hrestNeBot]
    have hmarginTop : ((1 : ℝ) : EReal) ≤ ∑ j : Fin p, term j := by
      rw [hsumTop]
      simp
    simpa [term] using hmarginTop

/-- If one shifted sublevel is already empty at level `ε`, a
single-coordinate witness gives an immediate sparse positive-margin certificate. -/
private theorem sparseMargin_of_empty_shiftedSublevel
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (j0 : Fin p)
    (ε : ℝ)
    (hε : 0 < ε)
    (hEmpty : ¬ (C ∩ {x : Fin n → ℝ | g j0 x ≤ (ε : EReal)}).Nonempty) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → Fin p, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ w j) ∧
          ∃ ε' : ℝ, 0 < ε' ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε' : ℝ) : EReal) ≤
                ∑ j : Fin m, ((w j : ℝ) : EReal) * g (idx j) x := by
  refine ⟨1, by simpa using Nat.succ_le_succ (Nat.zero_le n), (fun _ => j0), ?_, (fun _ => 1), ?_, ε, hε, ?_⟩
  · intro a b _
    simpa using (Subsingleton.elim a b)
  · intro j
    norm_num
  · intro x hxC
    have hsumEq :
        (∑ j : Fin 1, (((fun _ : Fin 1 => (1 : ℝ)) j : ℝ) : EReal) *
            g ((fun _ : Fin 1 => j0) j) x) = g j0 x := by
      simp
    by_contra hmargin
    have hmargin' : ¬ ((ε : ℝ) : EReal) ≤ g j0 x := by
      simpa [hsumEq] using hmargin
    have hxlt : g j0 x < (ε : EReal) := lt_of_not_ge hmargin'
    have hxle : g j0 x ≤ (ε : EReal) := hxlt.le
    exact hEmpty ⟨x, hxC, hxle⟩

/-- After excluding the easy empty-sublevel and empty-upper-hull
branches, Helly yields a shifted-infeasible finite subfamily of cardinal at most `n + 1`. -/
private theorem exists_small_infeasible_shifted_subfamily
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (g : Fin p → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin p, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (hgClosed : ∀ j : Fin p, IsClosed {q : (Fin n → ℝ) × ℝ | g j q.1 ≤ (q.2 : EReal)})
    (ε : ℝ)
    (hShiftGap :
      ¬ (⋂ j : Fin p, C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}).Nonempty) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → Fin p, Function.Injective idx ∧
        ¬ (⋂ j : Fin m, C ∩ {x : Fin n → ℝ | g (idx j) x ≤ (ε : EReal)}).Nonempty := by
  classical
  let D : Fin p → Set (Fin n → ℝ) :=
    fun j => C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}
  have hDclosed : ∀ j : Fin p, IsClosed (D j) := by
    intro j
    exact hCclosed.inter
      (sublevel_closed_convex_of_closedConvex (f := g j)
        ⟨(hgProper j).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (g j)).2 (hgClosed j)⟩ (ε)).1
  have hDconvex : ∀ j : Fin p, Convex ℝ (D j) := by
    intro j
    exact hCconvex.inter
      (sublevel_closed_convex_of_closedConvex (f := g j)
        ⟨(hgProper j).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (g j)).2 (hgClosed j)⟩ (ε)).2
  have hSmall :
      ∃ s : Finset (Fin p), s.card ≤ n + 1 ∧ ¬ (⋂ j ∈ s, D j).Nonempty := by
    by_cases hExists :
        ∃ s : Finset (Fin p), s.card ≤ n + 1 ∧ ¬ (⋂ j ∈ s, D j).Nonempty
    · exact hExists
    · exfalso
      have hAllSmall :
          ∀ s : Finset (Fin p), s.card ≤ Module.finrank ℝ (Fin n → ℝ) + 1 →
            (⋂ j ∈ s, D j).Nonempty := by
        intro s hs
        by_contra hsEmpty
        exact hExists ⟨s, by simpa [Module.finrank_fin_fun] using hs, hsEmpty⟩
      have hAll :
          (⋂ j : Fin p, D j).Nonempty := by
        have hHelly :=
          Convex.helly_theorem' (𝕜 := ℝ) (E := Fin n → ℝ)
            (F := D) (s := (Finset.univ : Finset (Fin p)))
            (by
              intro j hj
              exact hDconvex j)
            (by
              intro s hs hcard
              exact hAllSmall s (by simpa [Module.finrank_fin_fun] using hcard))
        simpa using hHelly
      exact hShiftGap hAll
  rcases hSmall with ⟨s, hs_card, hsEmpty⟩
  let m : ℕ := s.card
  let e : s ≃ Fin m := Finset.equivFin s
  let idx : Fin m → Fin p := fun j => (e.symm j : Fin p)
  have hidx : Function.Injective idx := by
    intro j1 j2 hEq
    apply e.symm.injective
    exact Subtype.ext hEq
  refine ⟨m, by simpa [m] using hs_card, idx, hidx, ?_⟩
  intro hne
  apply hsEmpty
  rcases hne with ⟨x, hx⟩
  refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
  intro j hj
  let jj : Fin m := e ⟨j, hj⟩
  have hxj : x ∈ D (idx jj) := Set.mem_iInter.mp hx jj
  simpa [D, idx, jj] using hxj

/-- An infeasible finite convex system has a zero-sublevel obstruction of size at most the dimension
plus one. -/
theorem exists_small_infeasible_zero_subfamily
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (g : Fin p → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin p, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (hgClosed : ∀ j : Fin p, IsClosed {q : (Fin n → ℝ) × ℝ | g j q.1 ≤ (q.2 : EReal)})
    (hZeroGap :
      ¬ (⋂ j : Fin p, C ∩ {x : Fin n → ℝ | g j x ≤ (0 : EReal)}).Nonempty) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → Fin p, Function.Injective idx ∧
        ¬ (⋂ j : Fin m, C ∩ {x : Fin n → ℝ | g (idx j) x ≤ (0 : EReal)}).Nonempty := by
  classical
  let D : Fin p → Set (Fin n → ℝ) :=
    fun j => C ∩ {x : Fin n → ℝ | g j x ≤ (0 : EReal)}
  have hDclosed : ∀ j : Fin p, IsClosed (D j) := by
    intro j
    exact hCclosed.inter
      (sublevel_closed_convex_of_closedConvex (f := g j)
        ⟨(hgProper j).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (g j)).2 (hgClosed j)⟩ (0)).1
  have hDconvex : ∀ j : Fin p, Convex ℝ (D j) := by
    intro j
    exact hCconvex.inter
      (sublevel_closed_convex_of_closedConvex (f := g j)
        ⟨(hgProper j).1, (lowerSemicontinuous_iff_isClosed_real_epigraph (g j)).2 (hgClosed j)⟩ (0)).2
  have hSmall :
      ∃ s : Finset (Fin p), s.card ≤ n + 1 ∧ ¬ (⋂ j ∈ s, D j).Nonempty := by
    by_cases hExists :
        ∃ s : Finset (Fin p), s.card ≤ n + 1 ∧ ¬ (⋂ j ∈ s, D j).Nonempty
    · exact hExists
    · exfalso
      have hAllSmall :
          ∀ s : Finset (Fin p), s.card ≤ Module.finrank ℝ (Fin n → ℝ) + 1 →
            (⋂ j ∈ s, D j).Nonempty := by
        intro s hs
        by_contra hsEmpty
        exact hExists ⟨s, by simpa [Module.finrank_fin_fun] using hs, hsEmpty⟩
      have hAll :
          (⋂ j : Fin p, D j).Nonempty := by
        have hHelly :=
          Convex.helly_theorem' (𝕜 := ℝ) (E := Fin n → ℝ)
            (F := D) (s := (Finset.univ : Finset (Fin p)))
            (by
              intro j hj
              exact hDconvex j)
            (by
              intro s hs hcard
              exact hAllSmall s (by simpa [Module.finrank_fin_fun] using hcard))
        simpa using hHelly
      exact hZeroGap hAll
  rcases hSmall with ⟨s, hs_card, hsEmpty⟩
  let m : ℕ := s.card
  let e : s ≃ Fin m := Finset.equivFin s
  let idx : Fin m → Fin p := fun j => (e.symm j : Fin p)
  have hidx : Function.Injective idx := by
    intro j1 j2 hEq
    apply e.symm.injective
    exact Subtype.ext hEq
  refine ⟨m, by simpa [m] using hs_card, idx, hidx, ?_⟩
  intro hne
  apply hsEmpty
  rcases hne with ⟨x, hx⟩
  refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
  intro j hj
  let jj : Fin m := e ⟨j, hj⟩
  have hxj : x ∈ D (idx jj) := Set.mem_iInter.mp hx jj
  simpa [D, idx, jj] using hxj

/-- If every active coordinate of `x` is finite, the weighted `EReal`
sum agrees with the coercion of the corresponding real sum of `toReal` values. -/
private theorem weightedSum_eq_coe_of_finite_on_support
    {n p : ℕ}
    (g : Fin p → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin p, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (lam : Fin p → ℝ)
    (x : Fin n → ℝ)
    (hSupportFinite : ∀ j : Fin p, lam j ≠ 0 → g j x ≠ (⊤ : EReal)) :
    (∑ j : Fin p, ((lam j : ℝ) : EReal) * g j x) =
      (((∑ j : Fin p, lam j * (g j x).toReal) : ℝ) : EReal) := by
  calc
    (∑ j : Fin p, ((lam j : ℝ) : EReal) * g j x)
        = ∑ j : Fin p, (((lam j * (g j x).toReal : ℝ) : EReal)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hj0 : lam j = 0
            · simp [hj0]
            · have htop : g j x ≠ (⊤ : EReal) := hSupportFinite j hj0
              have hbot : g j x ≠ (⊥ : EReal) := (hgProper j).2.2 x (by simp)
              have hterm :
                  (((lam j * (g j x).toReal : ℝ) : EReal)) =
                    ((lam j : EReal) * (((g j x).toReal : ℝ) : EReal)) := by
                simpa [EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc]
              calc
                ((lam j : EReal) * g j x)
                    = ((lam j : EReal) * (((g j x).toReal : ℝ) : EReal)) := by
                        rw [EReal.coe_toReal htop hbot]
                _ = (((lam j * (g j x).toReal : ℝ) : EReal)) := hterm.symm
    _ = (((∑ j : Fin p, lam j * (g j x).toReal) : ℝ) : EReal) := by
          symm
          exact ereal_coe_sum
            (s := (Finset.univ : Finset (Fin p)))
            (φ := fun j : Fin p => lam j * (g j x).toReal)

/-- Subtracting a finite real constant preserves proper convexity. -/
private theorem properConvex_shift_by_real
    {n : ℕ}
    {g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (ε : ℝ) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fun x => g x - ((ε : ℝ) : EReal)) := by
  refine ⟨?_, ?_, ?_⟩
  · change Convex ℝ (epigraph (Set.univ : Set (Fin n → ℝ))
        (fun x => g x - ((ε : ℝ) : EReal)))
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨_hpU, hpLe⟩
    rcases hq with ⟨_hqU, hqLe⟩
    have hpLe' : g p.1 ≤ ((p.2 + ε : ℝ) : EReal) := by
      refine (EReal.sub_le_iff_le_add ?_ ?_).1 hpLe
      · exact Or.inl (EReal.coe_ne_bot ε)
      · exact Or.inl (EReal.coe_ne_top ε)
    have hqLe' : g q.1 ≤ ((q.2 + ε : ℝ) : EReal) := by
      refine (EReal.sub_le_iff_le_add ?_ ?_).1 hqLe
      · exact Or.inl (EReal.coe_ne_bot ε)
      · exact Or.inl (EReal.coe_ne_top ε)
    have hpEpi : (p.1, p.2 + ε) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) g := by
      exact ⟨trivial, hpLe'⟩
    have hqEpi : (q.1, q.2 + ε) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) g := by
      exact ⟨trivial, hqLe'⟩
    have hcombo :
        a • (p.1, p.2 + ε) + b • (q.1, q.2 + ε) ∈
          epigraph (Set.univ : Set (Fin n → ℝ)) g :=
      hg.1 hpEpi hqEpi ha hb hab
    have hcomboLe :
        g ((a • p.1 + b • q.1)) ≤
          (((a * (p.2 + ε) + b * (q.2 + ε) : ℝ)) : EReal) := by
      simpa [epigraph, smul_eq_mul] using (show
        g ((a • (p.1, p.2 + ε) + b • (q.1, q.2 + ε)).1) ≤
          (((a • (p.1, p.2 + ε) + b • (q.1, q.2 + ε)).2 : ℝ) : EReal) from
        (show
          ((a • (p.1, p.2 + ε) + b • (q.1, q.2 + ε)) ∈
            epigraph (Set.univ : Set (Fin n → ℝ)) g) from hcombo).2)
    have hcomboLe' :
        g ((a • p.1 + b • q.1)) ≤
          (((a * p.2 + b * q.2 + ε : ℝ)) : EReal) := by
      have hEq : a * (p.2 + ε) + b * (q.2 + ε) = a * p.2 + b * q.2 + ε := by
        calc
          a * (p.2 + ε) + b * (q.2 + ε) = a * p.2 + b * q.2 + (a + b) * ε := by ring
          _ = a * p.2 + b * q.2 + ε := by rw [hab]; ring
      simpa [hEq] using hcomboLe
    have hshiftLe :
        g ((a • p.1 + b • q.1)) - ((ε : ℝ) : EReal) ≤
          (((a * p.2 + b * q.2 : ℝ)) : EReal) := by
      refine (EReal.sub_le_iff_le_add ?_ ?_).2 ?_
      · exact Or.inl (EReal.coe_ne_bot ε)
      · exact Or.inl (EReal.coe_ne_top ε)
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hcomboLe'
    refine ⟨trivial, ?_⟩
    simpa [smul_eq_mul, epigraph] using hshiftLe
  · rcases hg.2.1 with ⟨p, hp⟩
    refine ⟨(p.1, p.2 - ε), ?_⟩
    rcases hp with ⟨hpU, hpLe⟩
    refine ⟨hpU, ?_⟩
    have hEq :
        (((p.2 - ε : ℝ)) : EReal) + ((ε : ℝ) : EReal) = (p.2 : EReal) := by
      calc
        (((p.2 - ε : ℝ)) : EReal) + ((ε : ℝ) : EReal)
            = (((p.2 - ε + ε : ℝ)) : EReal) := by
                rw [← EReal.coe_add]
        _ = (p.2 : EReal) := by
              congr 1
              ring
    refine (EReal.sub_le_iff_le_add ?_ ?_).2 ?_
    · exact Or.inl (EReal.coe_ne_bot ε)
    · exact Or.inl (EReal.coe_ne_top ε)
    exact hEq.symm ▸ hpLe
  · intro x hxU
    have hne :
        g x + (((-ε : ℝ)) : EReal) ≠ (⊥ : EReal) :=
      (EReal.add_ne_bot_iff).2 ⟨hg.2.2 x hxU, EReal.coe_ne_bot (-ε)⟩
    simpa [sub_eq_add_neg] using hne

/-- Once translated-upper-hull geometry yields a real lower bound,
the remaining deterministic analytic step is to extend support-finite points of `C` to shifted
upper-hull points with matching active coordinates. -/
private theorem margin_of_shifted_bound_and_support_extension
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin p, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (ε : ℝ)
    (hε : 0 < ε)
    (lam : Fin p → ℝ)
    (hlam_nonneg : ∀ j : Fin p, 0 ≤ lam j)
    (hlam_ne_zero : lam ≠ 0)
    (α : ℝ)
    (hα_nonneg : 0 ≤ α)
    (hLower :
      ∀ u : Fin p → ℝ,
        (∃ y, y ∈ C ∧ ∀ j : Fin p, g j y ≤ ((u j + ε : ℝ) : EReal)) →
          α ≤ u ⬝ᵥ lam)
    (hSupportExtend :
      ∀ x : Fin n → ℝ, x ∈ C →
        (∀ j : Fin p, lam j ≠ 0 → g j x ≠ (⊤ : EReal)) →
          ∃ u : Fin p → ℝ,
            (∃ y, y ∈ C ∧ ∀ j : Fin p, g j y ≤ ((u j + ε : ℝ) : EReal)) ∧
              (∀ j : Fin p, lam j ≠ 0 → u j + ε = (g j x).toReal)) :
    ∃ ε' : ℝ, 0 < ε' ∧
      ∀ x : Fin n → ℝ, x ∈ C →
        ((ε' : ℝ) : EReal) ≤
          ∑ j : Fin p, ((lam j : ℝ) : EReal) * g j x := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin p, lam j := by
    exact Finset.sum_nonneg (by intro j hj; exact hlam_nonneg j)
  have hsum_ne_zero : ∑ j : Fin p, lam j ≠ 0 := by
    intro hsum0
    have hcoord_zero : ∀ j : Fin p, lam j = 0 := by
      intro j
      have hjle : lam j ≤ ∑ i : Fin p, lam i := by
        simpa using
          (Finset.single_le_sum
            (by intro i hi; exact hlam_nonneg i)
            (Finset.mem_univ j))
      have : lam j ≤ 0 := by simpa [hsum0] using hjle
      exact le_antisymm this (hlam_nonneg j)
    exact hlam_ne_zero (funext hcoord_zero)
  have hsum_pos : 0 < ∑ j : Fin p, lam j :=
    lt_of_le_of_ne hsum_nonneg (Ne.symm hsum_ne_zero)
  let ε' : ℝ := α + ε * ∑ j : Fin p, lam j
  have hε'_pos : 0 < ε' := by
    have hmul_pos : 0 < ε * ∑ j : Fin p, lam j := mul_pos hε hsum_pos
    dsimp [ε']
    linarith
  refine ⟨ε', hε'_pos, ?_⟩
  intro x hxC
  by_cases hTopSupport : ∃ j : Fin p, lam j ≠ 0 ∧ g j x = (⊤ : EReal)
  · rcases hTopSupport with ⟨j0, hj0nz, hj0top⟩
    have hj0pos : 0 < lam j0 := lt_of_le_of_ne (hlam_nonneg j0) (Ne.symm hj0nz)
    let term : Fin p → EReal := fun j => ((lam j : ℝ) : EReal) * g j x
    have htermTop : term j0 = (⊤ : EReal) := by
      have hmulTop : ((lam j0 : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
        simpa using (EReal.coe_mul_top_of_pos hj0pos)
      simpa [term, hj0top] using hmulTop
    have htermNeBot : ∀ j : Fin p, term j ≠ (⊥ : EReal) := by
      intro j
      by_cases hj0 : lam j = 0
      · simp [term, hj0]
      · by_cases hjtop : g j x = (⊤ : EReal)
        · have hjpos : 0 < lam j := lt_of_le_of_ne (hlam_nonneg j) (Ne.symm hj0)
          have htermTop' : term j = (⊤ : EReal) := by
            have hmulTop : ((lam j : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
              simpa using (EReal.coe_mul_top_of_pos hjpos)
            simpa [term, hjtop] using hmulTop
          simpa [htermTop']
        · have hbot : g j x ≠ (⊥ : EReal) := (hgProper j).2.2 x (by simp)
          have hEq : term j = (((lam j * (g j x).toReal : ℝ) : EReal)) := by
            have hterm :
                (((lam j * (g j x).toReal : ℝ) : EReal)) =
                  ((lam j : EReal) * (((g j x).toReal : ℝ) : EReal)) := by
              simpa [EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc]
            calc
              term j = ((lam j : EReal) * (((g j x).toReal : ℝ) : EReal)) := by
                  simp [term, EReal.coe_toReal hjtop hbot]
              _ = (((lam j * (g j x).toReal : ℝ) : EReal)) := hterm.symm
          rw [hEq]
          exact EReal.coe_ne_bot _
    have hrestNeBot :
        Finset.sum (Finset.univ.erase j0) term ≠ (⊥ : EReal) := by
      intro hbot
      rcases (WithBot.sum_eq_bot_iff (s := Finset.univ.erase j0) (f := term)).1 hbot with
        ⟨j, hjmem, hjbot⟩
      exact htermNeBot j hjbot
    have hsumTop : (∑ j : Fin p, term j) = (⊤ : EReal) := by
      calc
        (∑ j : Fin p, term j) = Finset.sum (Finset.univ.erase j0) term + term j0 := by
          simpa using
            (Finset.sum_erase_add (s := Finset.univ) (f := term)
              (a := j0) (by simp)).symm
        _ = (⊤ : EReal) := by
          simp [htermTop, hrestNeBot]
    have hmarginTop : ((ε' : ℝ) : EReal) ≤ ∑ j : Fin p, term j := by
      rw [hsumTop]
      simp
    simpa [term] using hmarginTop
  · have hSupportFinite : ∀ j : Fin p, lam j ≠ 0 → g j x ≠ (⊤ : EReal) := by
      intro j hjnz hjtop
      exact hTopSupport ⟨j, hjnz, hjtop⟩
    rcases hSupportExtend x hxC hSupportFinite with ⟨u, hu_mem, hu_match⟩
    have hLowerAtU : α ≤ u ⬝ᵥ lam := hLower u hu_mem
    have hcoord :
        ∀ j : Fin p, lam j * (g j x).toReal = lam j * u j + ε * lam j := by
      intro j
      by_cases hj0 : lam j = 0
      · simp [hj0]
      · have huj : u j + ε = (g j x).toReal := hu_match j hj0
        calc
          lam j * (g j x).toReal = lam j * (u j + ε) := by rw [← huj]
          _ = lam j * u j + ε * lam j := by ring
    have hsumReal :
        ∑ j : Fin p, lam j * (g j x).toReal = u ⬝ᵥ lam + ε * ∑ j : Fin p, lam j := by
      calc
        ∑ j : Fin p, lam j * (g j x).toReal
            = ∑ j : Fin p, (lam j * u j + ε * lam j) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                exact hcoord j
        _ = (∑ j : Fin p, lam j * u j) + ∑ j : Fin p, (ε * lam j) := by
              rw [Finset.sum_add_distrib]
        _ = u ⬝ᵥ lam + ε * ∑ j : Fin p, lam j := by
              simp [dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    have hrealMargin :
        ε' ≤ ∑ j : Fin p, lam j * (g j x).toReal := by
      rw [hsumReal]
      dsimp [ε']
      linarith
    have hrealMarginE :
        ((ε' : ℝ) : EReal) ≤ (((∑ j : Fin p, lam j * (g j x).toReal) : ℝ) : EReal) := by
      exact_mod_cast hrealMargin
    calc
      ((ε' : ℝ) : EReal) ≤ (((∑ j : Fin p, lam j * (g j x).toReal) : ℝ) : EReal) :=
        hrealMarginE
      _ = ∑ j : Fin p, ((lam j : ℝ) : EReal) * g j x := by
        symm
        exact weightedSum_eq_coe_of_finite_on_support
          g hgProper lam x hSupportFinite

/-- If the translated finite upper hull admits a lower bound by a
strictly positive weight vector on every coordinate, then no support-extension argument is
needed. Points outside the common effective domain are automatically handled because some
active coordinate contributes `⊤`, while common-domain points can be plugged directly into the
translated hull. -/
private theorem margin_of_shifted_bound_and_pos_weights
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin p, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (hp : 0 < p)
    (ε : ℝ)
    (hε : 0 < ε)
    (lam : Fin p → ℝ)
    (hlam_pos : ∀ j : Fin p, 0 < lam j)
    (α : ℝ)
    (hα_nonneg : 0 ≤ α)
    (hLower :
      ∀ u : Fin p → ℝ,
        (∃ y, y ∈ C ∧ ∀ j : Fin p, g j y ≤ ((u j + ε : ℝ) : EReal)) →
          α ≤ u ⬝ᵥ lam) :
    ∃ ε' : ℝ, 0 < ε' ∧
      ∀ x : Fin n → ℝ, x ∈ C →
        ((ε' : ℝ) : EReal) ≤
          ∑ j : Fin p, ((lam j : ℝ) : EReal) * g j x := by
  have hlam_nonneg : ∀ j : Fin p, 0 ≤ lam j := by
    intro j
    exact (hlam_pos j).le
  have hsum_nonneg : 0 ≤ ∑ j : Fin p, lam j := by
    exact Finset.sum_nonneg (by intro j hj; exact hlam_nonneg j)
  let j0 : Fin p := ⟨0, hp⟩
  have hsum_pos : 0 < ∑ j : Fin p, lam j := by
    have hj0_le :
        lam j0 ≤ ∑ j : Fin p, lam j := by
      simpa using
        (Finset.single_le_sum
          (by intro j hj; exact hlam_nonneg j)
          (Finset.mem_univ j0))
    exact lt_of_lt_of_le (hlam_pos j0) hj0_le
  let ε' : ℝ := α + ε * ∑ j : Fin p, lam j
  have hε'_pos : 0 < ε' := by
    dsimp [ε']
    have hmul_pos : 0 < ε * ∑ j : Fin p, lam j := mul_pos hε hsum_pos
    linarith
  refine ⟨ε', hε'_pos, ?_⟩
  intro x hxC
  by_cases hAllFinite : ∀ j : Fin p, g j x ≠ (⊤ : EReal)
  · let u : Fin p → ℝ := fun j => (g j x).toReal - ε
    have hu_mem :
        ∃ y, y ∈ C ∧ ∀ j : Fin p, g j y ≤ ((u j + ε : ℝ) : EReal) := by
      refine ⟨x, hxC, ?_⟩
      intro j
      have hbot : g j x ≠ (⊥ : EReal) := (hgProper j).2.2 x (by simp)
      have hEq :
          (((u j + ε : ℝ) : ℝ) : EReal) = g j x := by
        have hreal : u j + ε = (g j x).toReal := by
          dsimp [u]
          ring
        calc
          (((u j + ε : ℝ) : ℝ) : EReal) = ((((g j x).toReal : ℝ) : ℝ) : EReal) := by
            exact_mod_cast hreal
          _ = g j x := by rw [EReal.coe_toReal (hAllFinite j) hbot]
      rw [← hEq]
    have hLowerAtU : α ≤ u ⬝ᵥ lam := hLower u hu_mem
    have hsumReal :
        u ⬝ᵥ lam = ∑ j : Fin p, lam j * (g j x).toReal - ε * ∑ j : Fin p, lam j := by
      calc
        u ⬝ᵥ lam = ∑ j : Fin p, ((g j x).toReal - ε) * lam j := by
          simp [u, dotProduct]
        _ = ∑ j : Fin p, ((lam j * (g j x).toReal) - ε * lam j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
        _ = (∑ j : Fin p, lam j * (g j x).toReal) - ∑ j : Fin p, (ε * lam j) := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ j : Fin p, lam j * (g j x).toReal) - ε * ∑ j : Fin p, lam j := by
              rw [Finset.mul_sum]
    have hrealMargin :
        ε' ≤ ∑ j : Fin p, lam j * (g j x).toReal := by
      rw [hsumReal] at hLowerAtU
      dsimp [ε']
      linarith
    have hrealMarginE :
        ((ε' : ℝ) : EReal) ≤ (((∑ j : Fin p, lam j * (g j x).toReal) : ℝ) : EReal) := by
      exact_mod_cast hrealMargin
    calc
      ((ε' : ℝ) : EReal) ≤ (((∑ j : Fin p, lam j * (g j x).toReal) : ℝ) : EReal) :=
        hrealMarginE
      _ = ∑ j : Fin p, ((lam j : ℝ) : EReal) * g j x := by
        symm
        exact weightedSum_eq_coe_of_finite_on_support
          g hgProper lam x (fun j _ => hAllFinite j)
  · push_neg at hAllFinite
    rcases hAllFinite with ⟨j, hjtop⟩
    have hterm_top :
        ((lam j : ℝ) : EReal) * g j x = (⊤ : EReal) := by
      rw [hjtop]
      exact EReal.coe_mul_top_of_pos (hlam_pos j)
    have hrem_ne_bot :
        (Finset.sum (Finset.univ.erase j) (fun i : Fin p => ((lam i : ℝ) : EReal) * g i x)) ≠
          (⊥ : EReal) := by
      refine Finset.induction_on (Finset.univ.erase j) ?_ ?_
      · simp
      · intro a s ha hs
        rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
        constructor
        · have hga_ne_bot : g a x ≠ (⊥ : EReal) := (hgProper a).2.2 x (by simp)
          intro hbot
          rw [EReal.mul_eq_bot] at hbot
          simp [hga_ne_bot, not_lt_of_ge (hlam_nonneg a), (hlam_pos a).ne'] at hbot
        · exact hs
    have hsum_top :
        ∑ i : Fin p, ((lam i : ℝ) : EReal) * g i x = (⊤ : EReal) := by
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := j)
        (f := fun i : Fin p => ((lam i : ℝ) : EReal) * g i x) (Finset.mem_univ j), hterm_top]
      exact EReal.top_add_of_ne_bot hrem_ne_bot
    calc
      ((ε' : ℝ) : EReal) ≤ (⊤ : EReal) := by exact le_top
      _ = ∑ i : Fin p, ((lam i : ℝ) : EReal) * g i x := hsum_top.symm

/-- In the strictly positive lower-bound branch, any actual
translated-upper-hull point whose coordinates are nonpositive off `j` forces the `j`-th
coefficient of the support vector to be strictly positive. -/
private theorem pos_weight_of_pos_bound_and_nonpos_other
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (ε : ℝ)
    (lam : Fin p → ℝ)
    (hlam_nonneg : ∀ i : Fin p, 0 ≤ lam i)
    (δ : ℝ)
    (hδ_pos : 0 < δ)
    (hLower :
      ∀ u : Fin p → ℝ,
        (∃ y, y ∈ C ∧ ∀ i : Fin p, g i y ≤ ((u i + ε : ℝ) : EReal)) →
          δ ≤ u ⬝ᵥ lam)
    (j : Fin p)
    (u : Fin p → ℝ)
    (hu_mem :
      ∃ y, y ∈ C ∧ ∀ i : Fin p, g i y ≤ ((u i + ε : ℝ) : EReal))
    (hu_nonpos : ∀ i : Fin p, i ≠ j → u i ≤ 0) :
    0 < lam j := by
  by_contra hj
  have hj0 : lam j = 0 := le_antisymm (le_of_not_gt hj) (hlam_nonneg j)
  have hdot_nonpos : u ⬝ᵥ lam ≤ 0 := by
    calc
      u ⬝ᵥ lam = ∑ i : Fin p, u i * lam i := by simp [dotProduct, mul_comm]
      _ ≤ ∑ i : Fin p, 0 := by
            refine Finset.sum_le_sum ?_
            intro i hi
            by_cases hij : i = j
            · subst hij
              simp [hj0]
            · exact mul_nonpos_of_nonpos_of_nonneg (hu_nonpos i hij) (hlam_nonneg i)
      _ = 0 := by simp
  have hdot_ge : δ ≤ u ⬝ᵥ lam := hLower u hu_mem
  linarith

/-- In the boundary (`β ≥ 0`) branch, an actual translated-upper-hull
point which is nonpositive off `j` shows that any zero coefficient at `j` forces `β = 0`. -/
private theorem bound_eq_zero_of_zero_weight
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (ε : ℝ)
    (lam : Fin p → ℝ)
    (hlam_nonneg : ∀ i : Fin p, 0 ≤ lam i)
    (β : ℝ)
    (hβ_nonneg : 0 ≤ β)
    (hLower :
      ∀ u : Fin p → ℝ,
        (∃ y, y ∈ C ∧ ∀ i : Fin p, g i y ≤ ((u i + ε : ℝ) : EReal)) →
          β ≤ u ⬝ᵥ lam)
    (j : Fin p)
    (hj0 : lam j = 0)
    (u : Fin p → ℝ)
    (hu_mem :
      ∃ y, y ∈ C ∧ ∀ i : Fin p, g i y ≤ ((u i + ε : ℝ) : EReal))
    (hu_nonpos : ∀ i : Fin p, i ≠ j → u i ≤ 0) :
    β = 0 := by
  have hdot_nonpos : u ⬝ᵥ lam ≤ 0 := by
    calc
      u ⬝ᵥ lam = ∑ i : Fin p, u i * lam i := by simp [dotProduct, mul_comm]
      _ ≤ ∑ i : Fin p, 0 := by
            refine Finset.sum_le_sum ?_
            intro i hi
            by_cases hij : i = j
            · subst hij
              simp [hj0]
            · exact mul_nonpos_of_nonpos_of_nonneg (hu_nonpos i hij) (hlam_nonneg i)
      _ = 0 := by simp
  have hdot_ge : β ≤ u ⬝ᵥ lam := hLower u hu_mem
  have : β ≤ 0 := le_trans hdot_ge hdot_nonpos
  exact le_antisymm this hβ_nonneg

/-- The extended-real upper image at a real shift consists of vectors bounding the family values at a
common point after addition of the shift. Its coordinates may be positive infinity. -/
@[expose] def shiftedExtendedUpperImage
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (ε : ℝ) : Set (Fin p → EReal) :=
  {u : Fin p → EReal | ∃ x, x ∈ C ∧ ∀ j : Fin p, g j x ≤ u j + (ε : EReal)}

/-- Membership gives a common point whose constraint values lie below the shifted bounds. -/
theorem mem_shiftedExtendedUpperImage_iff {n m : ℕ} {C : Set (Fin n → ℝ)}
    {g : Fin m → (Fin n → ℝ) → EReal} {ε : ℝ} {u : Fin m → EReal} :
    u ∈ shiftedExtendedUpperImage C g ε ↔
      ∃ x ∈ C, ∀ j : Fin m, g j x ≤ u j + (ε : EReal) :=
  Iff.rfl

/-- If the individual shifted sublevels and all one-index deletions are feasible, then
the shifted extended upper image contains the vector with value `⊤` at the erased
index and zero at every other index. -/
theorem singleTop_mem_shiftedExtendedUpperImage
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (g : Fin p → (Fin n → ℝ) → EReal)
    (ε : ℝ)
    (hSublevelNonempty :
      ∀ j : Fin p, (C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}).Nonempty)
    (hEraseFeasible :
      ∀ j : Fin p,
        (⋂ i : {i : Fin p // i ≠ j},
          C ∩ {x : Fin n → ℝ | g i.1 x ≤ (ε : EReal)}).Nonempty)
    (j : Fin p) :
    let uTop : Fin p → EReal := fun i => if i = j then (⊤ : EReal) else 0
    uTop ∈ shiftedExtendedUpperImage C g ε ∧
      uTop j = (⊤ : EReal) ∧
        ∀ i : Fin p, i ≠ j → uTop i = 0 := by
  classical
  let uTop : Fin p → EReal := fun i => if i = j then (⊤ : EReal) else 0
  by_cases hExistsOther : ∃ i : Fin p, i ≠ j
  · rcases hExistsOther with ⟨i0, hi0⟩
    rcases hEraseFeasible j with ⟨x, hx⟩
    have hx_i0 : x ∈ C ∩ {x : Fin n → ℝ | g i0 x ≤ (ε : EReal)} :=
      Set.mem_iInter.mp hx ⟨i0, hi0⟩
    have hxC : x ∈ C := hx_i0.1
    refine ⟨?_, by simp [uTop], ?_⟩
    · refine ⟨x, hxC, ?_⟩
      intro i
      by_cases hij : i = j
      · subst hij
        simp [uTop]
      · have hxi : x ∈ C ∩ {x : Fin n → ℝ | g i x ≤ (ε : EReal)} :=
          Set.mem_iInter.mp hx ⟨i, hij⟩
        simpa [uTop, hij] using hxi.2
    · intro i hi
      simp [uTop, hi]
  · rcases hSublevelNonempty j with ⟨x, hxC, _hxj⟩
    refine ⟨?_, by simp [uTop], ?_⟩
    · refine ⟨x, hxC, ?_⟩
      intro i
      have hij : i = j := by
        by_contra hij
        exact hExistsOther ⟨i, hij⟩
      subst hij
      simp [uTop]
    · intro i hi
      simp [uTop, hi]

/-- The `EReal` weighted sum of the canonical `single-top` vector is
`0` as soon as the corresponding coefficient vanishes. -/
private theorem weightedSum_singleTop_eq_zero
    {p : ℕ}
    (lam : Fin p → ℝ)
    (j : Fin p)
    (hj0 : lam j = 0) :
    (∑ i : Fin p, ((lam i : ℝ) : EReal) * (if i = j then (⊤ : EReal) else 0)) = 0 := by
  calc
    (∑ i : Fin p, ((lam i : ℝ) : EReal) * (if i = j then (⊤ : EReal) else 0))
        = ∑ i : Fin p, (0 : EReal) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hij : i = j
            · subst hij
              simp [hj0]
            · simp [hij]
    _ = 0 := by simp

/-- A nonempty shifted real upper image excluding zero has a nonzero nonnegative support normal with a
nonnegative bound. A strictly positive bound is available when zero lies outside its closure. -/
private theorem exists_nonneg_support_shiftedRealUpperImage
    {n p : ℕ}
    (C : Set (Fin n → ℝ))
    (hCconvex : Convex ℝ C)
    (g : Fin p → (Fin n → ℝ) → EReal)
    (hgProper : ∀ j : Fin p, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g j))
    (ε : ℝ)
    (hShiftGap :
      ¬ (⋂ j : Fin p, C ∩ {x : Fin n → ℝ | g j x ≤ (ε : EReal)}).Nonempty)
    (hUpperHullNonempty :
      {u : Fin p → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin p, g j x ≤ (u j : EReal)}.Nonempty) :
    ∃ lam : Fin p → ℝ,
      (∀ j : Fin p, 0 ≤ lam j) ∧
        lam ≠ 0 ∧
          ((∃ β : ℝ,
              0 ≤ β ∧
                (∀ u : Fin p → ℝ,
                  (∃ y, y ∈ C ∧ ∀ j : Fin p, g j y ≤ ((u j + ε : ℝ) : EReal)) →
                    β ≤ u ⬝ᵥ lam)) ∨
            (∃ δ : ℝ,
              0 < δ ∧
                (∀ u : Fin p → ℝ,
                  (∃ y, y ∈ C ∧ ∀ j : Fin p, g j y ≤ ((u j + ε : ℝ) : EReal)) →
                    δ ≤ u ⬝ᵥ lam))) := by
  let T : Set (Fin p → ℝ) :=
    {u : Fin p → ℝ | ∃ x, x ∈ C ∧ ∀ j : Fin p, g j x ≤ ((u j + ε : ℝ) : EReal)}
  have hTconv :
      Convex ℝ T := by
    simpa [T] using
      convex_shiftedRealUpperImage
        C hCconvex g hgProper ε
  have hTupper :
      ∀ {u v : Fin p → ℝ}, u ∈ T → (∀ j : Fin p, u j ≤ v j) → v ∈ T := by
    intro u v hu huv
    exact
      mem_shiftedRealUpperImage_of_le
        C g ε hu huv
  have hTne : T.Nonempty := by
    simpa [T] using
      shiftedRealUpperImage_nonempty
        C g ε hUpperHullNonempty
  have hzeroNotMemT : (fun _ : Fin p => (0 : ℝ)) ∉ T := by
    simpa [T] using
      zero_not_mem_shiftedRealUpperImage
        C g ε hShiftGap
  by_cases hzeroMemClosureT : (fun _ : Fin p => (0 : ℝ)) ∈ closure T
  · rcases
        exists_oriented_upper_support
          T hTconv (by
            intro u v hu huv
            exact hTupper hu huv) hTne hzeroMemClosureT hzeroNotMemT with
      ⟨lam, β, hlam_nonneg, hlam_ne_zero, hβ_nonneg, hLowerT, _hOupper⟩
    refine ⟨lam, hlam_nonneg, hlam_ne_zero, Or.inl ?_⟩
    refine ⟨β, hβ_nonneg, ?_⟩
    intro u hu
    exact hLowerT u hu
  · rcases
        exists_pos_support_of_zero_not_mem_closure
          T hTconv hTne
          (by
            intro u v hu huv
            exact hTupper hu huv)
          hzeroMemClosureT with
      ⟨lam, δ, hlam_nonneg, hlam_ne_zero, hδ_pos, hLowerT⟩
    refine ⟨lam, hlam_nonneg, hlam_ne_zero, Or.inr ?_⟩
    refine ⟨δ, hδ_pos, ?_⟩
    intro u hu
    exact hLowerT u hu

/-- The real epigraph of the extended indicator of a closed set is the product of that set with the
closed nonnegative ray. -/
private theorem isClosed_realEpigraph_extendedIndicator
    {n : ℕ}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C) :
    IsClosed {p : (Fin n → ℝ) × ℝ | extendedIndicator C p.1 ≤ (p.2 : EReal)} := by
  have hEq :
      {p : (Fin n → ℝ) × ℝ | extendedIndicator C p.1 ≤ (p.2 : EReal)} =
        ((fun p : (Fin n → ℝ) × ℝ => p.1) ⁻¹' C) ∩
          ((fun p : (Fin n → ℝ) × ℝ => p.2) ⁻¹' Set.Ici (0 : ℝ)) := by
    ext p
    by_cases hx : p.1 ∈ C
    · simp [extendedIndicator, hx]
    · simp [extendedIndicator, hx]
  have hClosedMem : IsClosed (((fun p : (Fin n → ℝ) × ℝ => p.1) ⁻¹' C)) := by
    exact hCclosed.preimage continuous_fst
  have hClosedLower :
      IsClosed (((fun p : (Fin n → ℝ) × ℝ => p.2) ⁻¹' Set.Ici (0 : ℝ))) := by
    exact isClosed_Ici.preimage continuous_snd
  rw [hEq]
  exact hClosedMem.inter hClosedLower

/-- For an infeasible nonempty family of closed proper convex functions on the whole coordinate space
with no common nonzero nonincreasing recession direction, the convex hull of the Fenchel
conjugates is strictly negative at zero. -/
theorem convexHull_conjugates_zero_lt_zero
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ (Set.univ : Set (Fin n → ℝ)) ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, ∀ i : I, f i x ≤ (0 : EReal)) :
    convexHullFunctionFamily (fun i : I => ERealConvex.fenchelConjugate (f i)) 0 < (0 : EReal) := by
  classical
  let h : (Fin n → ℝ) → EReal :=
    convexHullFunctionFamily (fun i : I => ERealConvex.fenchelConjugate (f i))
  let k : (Fin n → ℝ) → EReal :=
    positivelyHomogeneousConvexFunctionGenerated h
  have hI : Nonempty I := not_isEmpty_iff.mp hInonempty
  have hfConjProper :
      ∀ i : I,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f i)) := by
    intro i
    exact proper_fenchelConjugate_of_proper (n := n) (f := f i) (hfProper i)
  have hhMinor :=
    convexHullFunctionFamily_greatest_convex_minorant
      (f := fun i : I => ERealConvex.fenchelConjugate (f i))
  have hhConvOn :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := by
    simpa [h] using hhMinor.1
  have hhLe :
      ∀ i : I, h ≤ fun x => ERealConvex.fenchelConjugate (f i) x := by
    simpa [h] using hhMinor.2.1
  have hhFinite :
      ∃ x : Fin n → ℝ, h x ≠ (⊤ : EReal) := by
    simpa [h] using
      (convexHullFunctionFamily_convex_and_exists_ne_top
        (hf := hfConjProper) hI).2
  have hkmax :
      (∃ C : ConvexCone ℝ ((Fin n → ℝ) × ℝ),
        (C : Set ((Fin n → ℝ) × ℝ)) =
          epigraph (S := (Set.univ : Set (Fin n → ℝ))) k ∧
        (0 : (Fin n → ℝ) × ℝ) ∈
          epigraph (S := (Set.univ : Set (Fin n → ℝ))) k) ∧
      (ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) k ∧
        PositivelyHomogeneous k ∧
        k 0 ≤ 0 ∧
        k ≤ h) ∧
      (∀ u : (Fin n → ℝ) → EReal,
        PositivelyHomogeneous u →
        ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) u →
        u 0 ≤ 0 →
        u ≤ h →
        u ≤ k) := by
    simpa [h, k] using
      (maximality_posHomogeneousHull (n := n) (h := h) hhConvOn)
  have hkConvOn :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) k := hkmax.2.1.1
  have hkPos : PositivelyHomogeneous k := hkmax.2.1.2.1
  have hk0le : k 0 ≤ 0 := hkmax.2.1.2.2.1
  have hkLe : k ≤ h := hkmax.2.1.2.2.2
  have hkConv : ConvexFunction k := by
    simpa [ConvexFunction] using hkConvOn
  have hk0_ne_top : k 0 ≠ (⊤ : EReal) := by
    intro hk0_top
    have : (⊤ : EReal) ≤ (0 : EReal) := by
      simpa [hk0_top] using hk0le
    exact (not_top_le_coe 0) this
  have hfenchel_h :
      ERealConvex.fenchelConjugate h =
        fun x => sSup (Set.range fun i : I => convexFunctionClosure (f i) x) := by
    simpa [h] using
      (ERealConvex.conjugate_convexHullFamily_conjugates
        (f := f) hfProper)
  have hsublevel_empty :
      {x : Fin n → ℝ | ERealConvex.fenchelConjugate h x ≤ (0 : EReal)} = (∅ : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · intro hx
      have hxle : ERealConvex.fenchelConjugate h x ≤ (0 : EReal) := hx
      apply False.elim
      apply hNotPrimal
      refine ⟨x, ?_⟩
      intro i
      have hi_le : convexFunctionClosure (f i) x ≤ ERealConvex.fenchelConjugate h x := by
        rw [hfenchel_h]
        exact le_sSup ⟨i, rfl⟩
      have hClosedConv_i : ERealFunction.ClosedConvexFunction (f i) := by
        refine ⟨?_, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩
        exact (hfProper i).1
      have hbot_i : ∀ y : Fin n → ℝ, f i y ≠ (⊥ : EReal) := by
        intro y
        exact (hfProper i).2.2 y (by simp)
      have hclosure_i :
          convexFunctionClosure (f i) = f i :=
        convexFunctionClosure_eq_of_closedConvexFunction
          (f := f i) hClosedConv_i hbot_i
      exact le_trans (by simpa [hclosure_i] using hi_le) hxle
    · intro hx
      exact False.elim hx
  have hnotTop : ¬ ∀ x : Fin n → ℝ, k x = ⊤ := by
    intro hall
    exact hk0_ne_top (hall 0)
  obtain ⟨Ck, _hCkclosed, _hCkconv, hcl, hCkEq⟩ :=
    ERealConvex.clConv_eq_coordinate_support_of_posHom
      (n := n) k hkPos hkConv hnotTop
  have hCkEq' :
      Ck = {xStar : Fin n → ℝ | ERealConvex.fenchelConjugate h xStar ≤ (0 : EReal)} := by
    calc
      Ck =
          {xStar : Fin n → ℝ |
            ∀ x : Fin n → ℝ, ((dotProduct x xStar : ℝ) : EReal) ≤ k x} := hCkEq
      _ =
          {xStar : Fin n → ℝ |
            ∀ x : Fin n → ℝ, ((dotProduct x xStar : ℝ) : EReal) ≤ h x} := by
          ext xStar
          constructor
          · intro hx x
            exact (hx x).trans (hkLe x)
          · intro hx
            let u : (Fin n → ℝ) → EReal := fun x => ((dotProduct x xStar : ℝ) : EReal)
            have hpos : PositivelyHomogeneous u := by
              intro x t _ht
              simp [u, dotProduct_smul, smul_eq_mul, EReal.coe_mul]
            have hconv : ConvexFunctionOn Set.univ u := by
              simpa only [u, sub_zero] using
                (convexFunctionOn_dotProduct_sub_const (n := n) xStar 0)
            have hzero : u 0 ≤ 0 := by simp [u]
            exact hkmax.2.2 u hpos hconv hzero hx
      _ = {xStar : Fin n → ℝ | ERealConvex.fenchelConjugate h xStar ≤ (0 : EReal)} := by
          simpa using
            (ERealConvex.supportingSet_eq_conjugate_zeroSublevel
              (n := n) h)
  have hclBot : clConv n k = fun _ : Fin n → ℝ => (⊥ : EReal) := by
    funext x
    calc
      clConv n k x = SupportFunction.coordinate Ck x := by
        simpa using congrArg (fun g : (Fin n → ℝ) → EReal => g x) hcl
      _ = SupportFunction.coordinate (∅ : Set (Fin n → ℝ)) x := by
        rw [hCkEq', hsublevel_empty]
      _ = (⊥ : EReal) := by
        simp [SupportFunction.coordinate_apply]
  have hdomK_univ :
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) k = Set.univ := by
    let domK : Set (Fin n → ℝ) :=
      effectiveDomain (Set.univ : Set (Fin n → ℝ)) k
    have hk0_dom : (0 : Fin n → ℝ) ∈ domK := by
      have hk0_lt : k 0 < (⊤ : EReal) := (lt_top_iff_ne_top).2 hk0_ne_top
      simpa [domK, effectiveDomain_eq] using
        (show (0 : Fin n → ℝ) ∈ {x : Fin n → ℝ | x ∈ Set.univ ∧ k x < (⊤ : EReal)} from
          ⟨by simp, hk0_lt⟩)
    by_cases hn : n = 0
    · subst hn
      ext x
      constructor
      · intro _hx
        simp
      · intro _hx
        have hx0 : x = 0 := Subsingleton.elim x 0
        simpa [domK, hx0] using hk0_dom
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      by_contra hdomK_ne
      have hdomK_conv : Convex ℝ domK := by
        simpa [domK] using
          (effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := k)
            (hf := hkConvOn))
      have hdomK_cone : IsConeSet n domK := by
        intro x hx t ht
        have hxlt : k x < (⊤ : EReal) := by
          simpa [domK, effectiveDomain_eq] using hx
        have htxlt : k (t • x) < (⊤ : EReal) := by
          by_cases hbot : k x = (⊥ : EReal)
          · have hEq : k (t • x) = (⊥ : EReal) := by
              calc
                k (t • x) = ((t : ℝ) : EReal) * k x := by
                  simpa using (hkPos x t ht)
                _ = ((t : ℝ) : EReal) * (⊥ : EReal) := by rw [hbot]
                _ = (⊥ : EReal) := by
                  exact EReal.mul_bot_of_pos (by exact_mod_cast ht)
            simpa [hEq]
          · have hneTop : k x ≠ (⊤ : EReal) := (lt_top_iff_ne_top).1 hxlt
            lift k x to ℝ using ⟨hneTop, hbot⟩ with r hr
            have hEq : k (t • x) = (((t * r : ℝ)) : EReal) := by
              calc
                k (t • x) = ((t : ℝ) : EReal) * k x := by
                  simpa using (hkPos x t ht)
                _ = ((t : ℝ) : EReal) * ((r : ℝ) : EReal) := by
                  rw [← hr]
                _ = (((t * r : ℝ)) : EReal) := by
                  simp [EReal.coe_mul]
            have hfinite_mul : (((t * r : ℝ)) : EReal) < (⊤ : EReal) := by
              have hne_mul :
                  (((t : ℝ) : EReal) * ((r : ℝ) : EReal)) ≠ (⊤ : EReal) := by
                refine (EReal.mul_ne_top _ _).2 ?_
                refine ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (EReal.coe_ne_bot _),
                  Or.inl (EReal.coe_ne_top _), Or.inr (EReal.coe_ne_top _)⟩
              have hne : ((((t * r : ℝ)) : EReal)) ≠ (⊤ : EReal) := by
                simpa [EReal.coe_mul] using hne_mul
              exact (lt_top_iff_ne_top).2 hne
            exact hEq ▸ hfinite_mul
        simpa [domK, effectiveDomain_eq] using
          (show t • x ∈ {y : Fin n → ℝ | y ∈ Set.univ ∧ k y < (⊤ : EReal)} from
            ⟨by simp, htxlt⟩)
      have hdomK_convCone : IsConvexCone n domK := ⟨hdomK_cone, hdomK_conv⟩
      rcases
          IsConvexCone.exists_subset_homogeneous_halfspace_of_ne_univ
            (n := n) hnpos domK hdomK_convCone hdomK_ne with
        ⟨b, hbne, hdomKsub⟩
      apply hNoCommonRecession
      refine ⟨b, hbne, ?_, ?_⟩
      · intro x hx t ht
        simp
      · intro i x t ht
        have hdomConj_sub :
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f i)) ⊆ domK := by
          intro xStar hxStar
          have hxStar_lt : ERealConvex.fenchelConjugate (f i) xStar < (⊤ : EReal) := by
            simpa [effectiveDomain_eq] using hxStar
          have hk_le_i : k xStar ≤ ERealConvex.fenchelConjugate (f i) xStar :=
            le_trans (hkLe xStar) (hhLe i xStar)
          have hk_ne_top : k xStar ≠ (⊤ : EReal) := by
            intro hk_top
            have : (⊤ : EReal) ≤ ERealConvex.fenchelConjugate (f i) xStar := by
              simpa [hk_top] using hk_le_i
            exact (lt_top_iff_ne_top.mp hxStar_lt) ((top_le_iff).1 this)
          have hk_lt : k xStar < (⊤ : EReal) := (lt_top_iff_ne_top).2 hk_ne_top
          simpa [domK, effectiveDomain_eq] using
            (show xStar ∈ {y : Fin n → ℝ | y ∈ Set.univ ∧ k y < (⊤ : EReal)} from
              ⟨by simp, hk_lt⟩)
        have hdot_nonpos :
            ∀ xStar ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f i)),
              dotProduct xStar b ≤ 0 := by
          intro xStar hxStar
          exact hdomKsub (hdomConj_sub hxStar)
        have hSuppLeZero :
            SupportFunction.coordinate
                (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f i))) b ≤
              ((0 : ℝ) : EReal) := by
          exact
            (SupportFunction.coordinate_le_coe_iff (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f i))) b 0).2 hdot_nonpos
        have hClosedConv_i : ERealFunction.ClosedConvexFunction (f i) := by
          refine ⟨?_, (lowerSemicontinuous_iff_isClosed_real_epigraph (f i)).2 (hfClosed i)⟩
          exact (hfProper i).1
        have hRecFun_i :=
          ERealConvex.support_domain_conjugate_eq_recession (f i) (hfProper i) hClosedConv_i
        have hRecCone_i : b ∈ recessionConeEReal (f i) := by
          change recessionFunctionEReal (f i) b ≤ 0
          rw [← hRecFun_i]
          simpa only [← effectiveDomain_univ_eq_effective_domain, EReal.coe_zero] using hSuppLeZero
        rcases
            ERealFunction.exists_sublevel_eq_recessionConeEReal
              (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i) with
          ⟨α, hα_nonempty, hRecEq_i⟩
        have hSubRec :
            b ∈ Set.rayRecessionCone ℝ {y : Fin n → ℝ | f i y ≤ (α : EReal)} := by
          simpa [hRecEq_i] using hRecCone_i
        exact
          ERealFunction.ray_le_of_mem_recessionCone_sublevel
            (f := f i) (hfProper := hfProper i) (hfClosed := hfClosed i)
            (α := α) hα_nonempty hSubRec x t ht
  have hclEqClosure : clConv n k = convexFunctionClosure k := by
    calc
      clConv n k = ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate k) := by
        symm
        simpa using (fenchelConjugate_biconjugate_eq_clConv (n := n) (f := k))
      _ = convexFunctionClosure k := by
        simpa using
          (ERealConvex.biconjugate_eq_convexFunctionClosure (f := k) hkConv)
  have hri_univ :
      euclideanRelativeInterior n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = Set.univ := by
    simpa using
      (euclideanRelativeInterior_affineSubspace_eq n
        (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
  have h0ri :
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) k) := by
    simpa [hdomK_univ, hri_univ]
  have hk0_bot : k 0 = (⊥ : EReal) := by
    by_cases hproperK : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) k
    · have hkagree :
          convexFunctionClosure k 0 = k 0 :=
        (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
          (f := k) hproperK).2 0 h0ri
      have hcl0 :
          convexFunctionClosure k 0 = (⊥ : EReal) := by
        have := congrArg (fun g : (Fin n → ℝ) → EReal => g 0) hclEqClosure
        simpa [hclBot] using this.symm
      exact hkagree.symm.trans hcl0
    · have himproperK :
          ImproperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) k := ⟨hkConvOn, hproperK⟩
      have hkagree :
          convexFunctionClosure k 0 = k 0 :=
        convexFunctionClosure_agrees_on_ri_of_improper (f := k) himproperK 0 h0ri
      have hcl0 :
          convexFunctionClosure k 0 = (⊥ : EReal) := by
        have := congrArg (fun g : (Fin n → ℝ) → EReal => g 0) hclEqClosure
        simpa [hclBot] using this.symm
      exact hkagree.symm.trans hcl0
  by_contra hh0_nonneg
  have hh0_nonneg' : (0 : EReal) ≤ h 0 := le_of_not_gt hh0_nonneg
  have hk0_repr :
      k 0 =
        sInf
          {z : EReal |
            ∃ lam : ℝ, 0 ≤ lam ∧ z = rightScalarMultiple h lam (0 : Fin n → ℝ)} := by
    simpa [k, h] using
      (infimumRepresentation_posHomogeneousHull (n := n) (h := h) hhConvOn hhFinite).1
        (0 : Fin n → ℝ)
  rcases hhFinite with ⟨x0, hx0_ne_top⟩
  have hx0_dom : x0 ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) h := by
    have hx0_lt : h x0 < (⊤ : EReal) := (lt_top_iff_ne_top).2 hx0_ne_top
    simpa [effectiveDomain_eq] using
      (show x0 ∈ {x : Fin n → ℝ | x ∈ Set.univ ∧ h x < (⊤ : EReal)} from
        ⟨by simp, hx0_lt⟩)
  have hne_epi_h :
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → ℝ)) h) :=
    (nonempty_epigraph_iff_nonempty_effectiveDomain
      (S := (Set.univ : Set (Fin n → ℝ))) (f := h)).2 ⟨x0, hx0_dom⟩
  have hsInf_nonneg :
      (0 : EReal) ≤
        sInf
          {z : EReal |
            ∃ lam : ℝ, 0 ≤ lam ∧ z = rightScalarMultiple h lam (0 : Fin n → ℝ)} := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨lam, hlam, rfl⟩
    by_cases hlam0 : lam = 0
    · simp [hlam0, rightScalarMultiple_zero_eval (f := h) hne_epi_h (0 : Fin n → ℝ)]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      have hmul_nonneg :
          (0 : EReal) ≤ ((lam : ℝ) : EReal) * h 0 := by
        exact mul_nonneg (by exact_mod_cast le_of_lt hlam_pos) hh0_nonneg'
      simpa [rightScalarMultiple_pos (f := h) (lam := lam) hhConvOn hlam_pos] using hmul_nonneg
  have hk0_nonneg : (0 : EReal) ≤ k 0 := by
    simpa [hk0_repr] using hsInf_nonneg
  have : (0 : EReal) ≤ (⊥ : EReal) := by
    simpa [hk0_bot] using hk0_nonneg
  exact (not_le_of_gt (EReal.bot_lt_coe 0)) this

/-- Package a sparse nonnegative margin witness on `R^n` into the support-bounded
`Finsupp` format, allowing a noninjective finite index map and aggregating duplicates
fiberwise. -/
theorem boundedFinsuppMargin_of_indexedMargin_univ
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (hfinite :
      ∃ m : ℕ, m ≤ n + 1 ∧
        ∃ idx : Fin m → I, ∃ w : Fin m → ℝ,
          (∀ j : Fin m, 0 ≤ w j) ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ,
                ((ε : ℝ) : EReal) ≤
                  ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ,
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  rcases hfinite with ⟨m, hm, idx, w, hw_nonneg, ε, hε, hmargin⟩
  let s : Finset I := Finset.univ.image idx
  let μ : I → ℝ := fun i => (Finset.univ.filter (fun j : Fin m => idx j = i)).sum w
  let t : Finset I := s.filter (fun i => μ i ≠ 0)
  let m' : ℕ := t.card
  let e : t ≃ Fin m' := t.equivFin
  let idx' : Fin m' → I := fun j => (e.symm j).1
  let w' : Fin m' → ℝ := fun j => μ (idx' j)
  have hμ_nonneg : ∀ i : I, 0 ≤ μ i := by
    intro i
    refine Finset.sum_nonneg ?_
    intro j hj
    exact hw_nonneg j
  have hm'le : m' ≤ n + 1 := by
    calc
      m' = t.card := rfl
      _ ≤ s.card := by
        simpa [t] using (Finset.card_filter_le (s := s) (p := fun i => μ i ≠ 0))
      _ ≤ m := by
        simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := idx))
      _ ≤ n + 1 := hm
  have hidx' : Function.Injective idx' := by
    intro j1 j2 hEq
    have hSubtypeEq : e.symm j1 = e.symm j2 := by
      exact Subtype.ext hEq
    exact e.symm.injective hSubtypeEq
  have hw'_nonneg : ∀ j : Fin m', 0 ≤ w' j := by
    intro j
    exact hμ_nonneg (idx' j)
  have hmargin' :
      ∀ x : Fin n → ℝ,
        ((ε : ℝ) : EReal) ≤
          ∑ j : Fin m', ((w' j : ℝ) : EReal) * f (idx' j) x := by
    intro x
    have hmaps :
        ∀ j ∈ (Finset.univ : Finset (Fin m)), idx j ∈ s := by
      intro j hj
      exact Finset.mem_image_of_mem idx hj
    have hfiber :
        ∀ i : I,
          ((μ i : ℝ) : EReal) * f i x =
            Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
              (fun j => ((w j : ℝ) : EReal) * f (idx j) x) := by
      intro i
      have hsum_mul_right :
          ∀ s0 : Finset (Fin m),
            (Finset.sum s0 (fun j => ((w j : ℝ) : EReal))) * f i x =
              Finset.sum s0 (fun j => ((w j : ℝ) : EReal) * f i x) := by
        intro s0
        refine Finset.induction_on s0 ?_ ?_
        · simp
        · intro a s ha hs
          have hs_nonneg :
              (0 : EReal) ≤ Finset.sum s (fun j => ((w j : ℝ) : EReal)) := by
            refine Finset.sum_nonneg ?_
            intro j hj
            exact_mod_cast hw_nonneg j
          have ha_nonneg : (0 : EReal) ≤ ((w a : ℝ) : EReal) := by
            exact_mod_cast hw_nonneg a
          calc
            (Finset.sum (insert a s) (fun j => ((w j : ℝ) : EReal))) * f i x
                = ((((w a : ℝ) : EReal) + Finset.sum s (fun j => ((w j : ℝ) : EReal))) * f i x) := by
                    simp [Finset.sum_insert, ha]
            _ =
                (((w a : ℝ) : EReal) * f i x) +
                  (Finset.sum s (fun j => ((w j : ℝ) : EReal)) * f i x) := by
                    exact EReal.right_distrib_of_nonneg ha_nonneg hs_nonneg
            _ =
                (((w a : ℝ) : EReal) * f i x) +
                  Finset.sum s (fun j => ((w j : ℝ) : EReal) * f i x) := by
                    rw [hs]
            _ =
                Finset.sum (insert a s) (fun j => ((w j : ℝ) : EReal) * f i x) := by
                    simp [Finset.sum_insert, ha]
      have hμ_coe :
          ((μ i : ℝ) : EReal) =
            Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
              (fun j => ((w j : ℝ) : EReal)) := by
        simpa [μ] using
          (ereal_coe_sum
            (s := Finset.univ.filter (fun j : Fin m => idx j = i)) (φ := w))
      calc
        ((μ i : ℝ) : EReal) * f i x =
            (Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
              (fun j => ((w j : ℝ) : EReal))) * f i x := by
              rw [hμ_coe]
        _ = Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
              (fun j => ((w j : ℝ) : EReal) * f (idx j) x) := by
              calc
                (Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
                    (fun j => ((w j : ℝ) : EReal))) * f i x =
                  Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
                    (fun j => ((w j : ℝ) : EReal) * f i x) := by
                      exact hsum_mul_right
                        (Finset.univ.filter (fun j : Fin m => idx j = i))
                _ =
                    Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
                      (fun j => ((w j : ℝ) : EReal) * f (idx j) x) := by
                      refine Finset.sum_congr rfl ?_
                      intro j hj
                      have hji : idx j = i := (Finset.mem_filter.1 hj).2
                      simp [hji]
    have hsum_s :
        Finset.sum s (fun i => ((μ i : ℝ) : EReal) * f i x) =
          ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
      calc
        Finset.sum s (fun i => ((μ i : ℝ) : EReal) * f i x) =
            Finset.sum s
              (fun i =>
                Finset.sum (Finset.univ.filter (fun j : Fin m => idx j = i))
                  (fun j => ((w j : ℝ) : EReal) * f (idx j) x)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                exact hfiber i
        _ = Finset.sum (Finset.univ : Finset (Fin m))
              (fun j => ((w j : ℝ) : EReal) * f (idx j) x) := by
              simpa [s] using
                (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m))) (t := s)
                  (g := idx) (f := fun j : Fin m => ((w j : ℝ) : EReal) * f (idx j) x) hmaps)
        _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
              simp
    have hsum_t :
        Finset.sum t (fun i => ((μ i : ℝ) : EReal) * f i x) =
          Finset.sum s (fun i => ((μ i : ℝ) : EReal) * f i x) := by
      have hsum' :
          Finset.sum (s.filter (fun i => μ i ≠ 0))
            (fun i => ((μ i : ℝ) : EReal) * f i x) =
            Finset.sum s (fun i => ((μ i : ℝ) : EReal) * f i x) := by
          refine (Finset.sum_filter_of_ne (s := s) (p := fun i => μ i ≠ 0)
            (f := fun i => ((μ i : ℝ) : EReal) * f i x) ?_)
          intro i hi hne
          by_contra hμ
          exact hne (by simp [hμ])
      simpa [t] using hsum'
    have hsum_reindex :
        (∑ j : Fin m', ((w' j : ℝ) : EReal) * f (idx' j) x) =
          Finset.sum t (fun i => ((μ i : ℝ) : EReal) * f i x) := by
      calc
        (∑ j : Fin m', ((w' j : ℝ) : EReal) * f (idx' j) x) =
            ∑ i : t, ((μ i.1 : ℝ) : EReal) * f i.1 x := by
              refine (Fintype.sum_equiv e.symm
                (fun j : Fin m' => ((w' j : ℝ) : EReal) * f (idx' j) x)
                (fun i : t => ((μ i.1 : ℝ) : EReal) * f i.1 x) ?_)
              intro j
              simp [w', idx']
        _ = Finset.sum t (fun i => ((μ i : ℝ) : EReal) * f i x) := by
              simpa using
                (Finset.sum_attach t (fun i : I => ((μ i : ℝ) : EReal) * f i x))
    calc
      ((ε : ℝ) : EReal) ≤ ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := hmargin x
      _ = Finset.sum s (fun i => ((μ i : ℝ) : EReal) * f i x) := hsum_s.symm
      _ = Finset.sum t (fun i => ((μ i : ℝ) : EReal) * f i x) := hsum_t.symm
      _ = ∑ j : Fin m', ((w' j : ℝ) : EReal) * f (idx' j) x := hsum_reindex.symm
  have hfiniteInjective :
      ∃ m'' : ℕ, m'' ≤ n + 1 ∧
        ∃ idx'' : Fin m'' → I, Function.Injective idx'' ∧ ∃ w'' : Fin m'' → ℝ,
          (∀ j : Fin m'', 0 ≤ w'' j) ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ, x ∈ (Set.univ : Set (Fin n → ℝ)) →
                ((ε : ℝ) : EReal) ≤
                  ∑ j : Fin m'', ((w'' j : ℝ) : EReal) * f (idx'' j) x := by
    refine ⟨m', hm'le, idx', hidx', w', hw'_nonneg, ε, hε, ?_⟩
    intro x _hx
    exact hmargin' x
  rcases
      boundedFinsuppMargin_of_sparseFiniteMargin
        (C := (Set.univ : Set (Fin n → ℝ))) (f := f) hfiniteInjective with
    ⟨lam, hlam_nonneg, hcard, ε, hε, hmarginU⟩
  refine ⟨lam, hlam_nonneg, hcard, ε, hε, ?_⟩
  intro x
  exact hmarginU x (by simp)

/-- Push a uniform positive margin with nonnegative weights on a subtype of the index type
forward to an ambient `Finsupp` certificate. The support has at most `n + 1` elements,
and repeated indices are aggregated. -/
theorem boundedFinsuppMargin_of_subtypeIndexedMargin
    {n : ℕ} {I : Type*} {p : I → Prop}
    (f : I → (Fin n → ℝ) → EReal)
    (hfinite :
      ∃ m : ℕ, m ≤ n + 1 ∧
        ∃ idx : Fin m → Subtype p, ∃ w : Fin m → ℝ,
          (∀ j : Fin m, 0 ≤ w j) ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ,
                ((ε : ℝ) : EReal) ≤
                  ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j).1 x) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ,
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  rcases hfinite with ⟨m, hm, idx, w, hw, ε, hε, hmargin⟩
  exact boundedFinsuppMargin_of_indexedMargin_univ f
    ⟨m, hm, Subtype.val ∘ idx, w, hw, ε, hε, hmargin⟩

/-- A negative convex-hull value at zero supplies at most `n + 1` affinely independent points with barycenter zero, positive weights, and negative weighted conjugate cost. -/
private theorem exists_sparse_conjugate_origin_witness
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hHullZeroNeg :
      convexHullFunctionFamily (fun i : I => ERealConvex.fenchelConjugate (f i)) 0 < (0 : EReal)) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → I, ∃ xStar : Fin m → Fin n → ℝ, ∃ w : Fin m → ℝ,
        w ∈ stdSimplex ℝ (Fin m) ∧
          (∀ j : Fin m, w j ≠ 0) ∧
          (0 : Fin n → ℝ) = (∑ j, w j • xStar j) ∧
          AffineIndependent ℝ xStar ∧
          (∑ j : Fin m, ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j)) <
            (0 : EReal) := by
  classical
  have hfConj :
      ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f i)) := by
    intro i
    exact proper_fenchelConjugate_of_proper (n := n) (f := f i) (hfProper i)
  have hrepr :
      convexHullFunctionFamily (fun i : I => ERealConvex.fenchelConjugate (f i)) 0 =
        sInf
          {z : EReal |
            ∃ m : Nat, m ≤ n + 1 ∧
              ∃ (idx : Fin m → I) (xStar : Fin m → Fin n → ℝ) (w : Fin m → ℝ),
                w ∈ stdSimplex ℝ (Fin m) ∧
                  (∀ j : Fin m, w j ≠ 0) ∧
                  (0 : Fin n → ℝ) = (∑ j, w j • xStar j) ∧
                  AffineIndependent ℝ xStar ∧
                  z = ∑ j : Fin m, ((w j : ℝ) : EReal) *
                    ERealConvex.fenchelConjugate (f (idx j)) (xStar j)} := by
    simpa using
      (ReasLib.Analysis.Convex.convexHullFunctionFamily_eq_sInf_affineIndependent
        (f := fun i : I => ERealConvex.fenchelConjugate (f i)) hfConj (0 : Fin n → ℝ))
  have hsInfNeg :
      sInf
        {z : EReal |
          ∃ m : Nat, m ≤ n + 1 ∧
            ∃ (idx : Fin m → I) (xStar : Fin m → Fin n → ℝ) (w : Fin m → ℝ),
              w ∈ stdSimplex ℝ (Fin m) ∧
                (∀ j : Fin m, w j ≠ 0) ∧
                (0 : Fin n → ℝ) = (∑ j, w j • xStar j) ∧
                AffineIndependent ℝ xStar ∧
                z = ∑ j : Fin m, ((w j : ℝ) : EReal) *
                  ERealConvex.fenchelConjugate (f (idx j)) (xStar j)} < (0 : EReal) := by
    simpa [hrepr] using hHullZeroNeg
  rcases (sInf_lt_iff.mp hsInfNeg) with ⟨z, hzmem, hzlt⟩
  rcases hzmem with ⟨m, hm, idx, xStar, w, hw, hwnz, hx0, hAff, hzEq⟩
  refine ⟨m, hm, idx, xStar, w, hw, hwnz, hx0, hAff, ?_⟩
  simpa [hzEq] using hzlt

/-- A convex combination with barycenter zero and negative weighted conjugate cost gives a uniform positive weighted-sum margin by Fenchel’s inequality. -/
private theorem margin_of_conjugate_origin_witness
    {n m : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (idx : Fin m → I)
    (xStar : Fin m → Fin n → ℝ)
    (w : Fin m → ℝ)
    (hw : w ∈ stdSimplex ℝ (Fin m))
    (hwnz : ∀ j : Fin m, w j ≠ 0)
    (hx0 : (0 : Fin n → ℝ) = (∑ j, w j • xStar j))
    (hObjNeg :
      (∑ j : Fin m, ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j)) <
        (0 : EReal)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin n → ℝ,
        ((ε : ℝ) : EReal) ≤
          ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
  classical
  have hw_nonneg : ∀ j : Fin m, 0 ≤ w j := hw.1
  have hw_pos : ∀ j : Fin m, 0 < w j := by
    intro j
    exact lt_of_le_of_ne (hw_nonneg j) (Ne.symm (hwnz j))
  let obj : EReal :=
    ∑ j : Fin m, ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j)
  have hObjEq : obj =
      ∑ j : Fin m, ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j) := rfl
  have hObjLtZero : obj < (0 : EReal) := by simpa [obj] using hObjNeg
  have hObjNeTop : obj ≠ ⊤ := by
    exact ne_of_lt (lt_of_lt_of_le hObjLtZero le_top)
  have hConjNeBot :
      ∀ j : Fin m, ERealConvex.fenchelConjugate (f (idx j)) (xStar j) ≠ (⊥ : EReal) := by
    intro j
    exact (proper_fenchelConjugate_of_proper (n := n) (f := f (idx j)) (hfProper (idx j))).2.2
      (xStar j) (by simp)
  have hTermNeBot :
      ∀ j : Fin m,
        ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j) ≠ (⊥ : EReal) := by
    intro j
    refine (EReal.mul_ne_bot ((w j : ℝ) : EReal) (ERealConvex.fenchelConjugate (f (idx j)) (xStar j))).2 ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · left
      exact EReal.coe_ne_bot _
    · right
      exact hConjNeBot j
    · left
      exact EReal.coe_ne_top _
    · left
      exact (EReal.coe_nonneg).2 (hw_nonneg j)
  have hObjNeBot : obj ≠ (⊥ : EReal) := by
    have hsum_ne_bot :
        (∑ j : Fin m, ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j)) ≠
          (⊥ : EReal) := by
      exact EReal.finset_sum_ne_bot Finset.univ
        (fun j : Fin m => ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j))
        (by intro j hj; exact hTermNeBot j)
    simpa [obj] using hsum_ne_bot
  let ε : ℝ := -obj.toReal
  have hε_pos : 0 < ε := by
    have hObjLtZero' : ((obj.toReal : ℝ) : EReal) < (0 : EReal) := by
      simpa [EReal.coe_toReal hObjNeTop hObjNeBot] using hObjLtZero
    have hObjToRealLtZero : obj.toReal < 0 := by
      exact (EReal.coe_lt_coe_iff).1 hObjLtZero'
    dsimp [ε]
    linarith
  refine ⟨ε, hε_pos, ?_⟩
  intro x
  have hsum_vec :
      ∑ j : Fin m, w j • xStar j = (0 : Fin n → ℝ) := by
    exact hx0.symm
  have hsum_dot_real :
      ∑ j : Fin m, x ⬝ᵥ (w j • xStar j) = 0 := by
    calc
      ∑ j : Fin m, x ⬝ᵥ (w j • xStar j) = x ⬝ᵥ (∑ j : Fin m, w j • xStar j) := by
        symm
        simpa using
          (dotProduct_sum (u := x) (s := (Finset.univ : Finset (Fin m)))
            (v := fun j : Fin m => w j • xStar j))
      _ = 0 := by simp [hsum_vec]
  have hterm :
      ∀ j : Fin m,
        (((x ⬝ᵥ (w j • xStar j) : ℝ) : EReal)) ≤
          ((w j : ℝ) : EReal) * f (idx j) x +
            ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j) := by
    intro j
    let gj : (Fin n → ℝ) → EReal := fun y => ((w j : ℝ) : EReal) * f (idx j) y
    have hgj_conj :
        ERealConvex.fenchelConjugate gj =
          rightScalarMultiple (ERealConvex.fenchelConjugate (f (idx j))) (w j) := by
      simpa [gj] using
        (ERealConvex.fenchelConjugate_scaling (n := n) (f := f (idx j)) (hf := hfProper (idx j))
          (hlam := hw_nonneg j)).1
    have hconvStar :
        ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate (f (idx j))) := by
      have hconv' : ConvexFunction (ERealConvex.fenchelConjugate (f (idx j))) :=
        (fenchelConjugate_closedConvex (n := n) (f := f (idx j))).2
      simpa [ConvexFunction] using hconv'
    have hEval :
        ERealConvex.fenchelConjugate gj (w j • xStar j) =
          ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j) := by
      rw [hgj_conj]
      calc
        rightScalarMultiple (ERealConvex.fenchelConjugate (f (idx j))) (w j) (w j • xStar j) =
            ((w j : ℝ) : EReal) *
              ERealConvex.fenchelConjugate (f (idx j)) ((w j)⁻¹ • (w j • xStar j)) := by
          exact rightScalarMultiple_pos (f := ERealConvex.fenchelConjugate (f (idx j))) (lam := w j)
            hconvStar (hw_pos j) (w j • xStar j)
        _ = ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j) := by
          have hwj_ne : w j ≠ 0 := hwnz j
          simp [hwj_ne]
    have hbasic :
        (((x ⬝ᵥ (w j • xStar j) : ℝ) : EReal) - gj x) ≤
          ERealConvex.fenchelConjugate gj (w j • xStar j) := by
      unfold fenchelConjugate
      exact le_sSup ⟨x, rfl⟩
    have hbasic' :
        (((x ⬝ᵥ (w j • xStar j) : ℝ) : EReal)) ≤
          gj x + ERealConvex.fenchelConjugate gj (w j • xStar j) := by
      have hgj_ne_bot : gj x ≠ (⊥ : EReal) := by
        dsimp [gj]
        refine (EReal.mul_ne_bot ((w j : ℝ) : EReal) (f (idx j) x)).2 ?_
        refine ⟨?_, ?_, ?_, ?_⟩
        · left
          exact EReal.coe_ne_bot _
        · right
          exact (hfProper (idx j)).2.2 x (by simp)
        · left
          exact EReal.coe_ne_top _
        · left
          exact (EReal.coe_nonneg).2 (hw_nonneg j)
      have hconj_ne_bot :
          ERealConvex.fenchelConjugate gj (w j • xStar j) ≠ (⊥ : EReal) := by
        rw [hEval]
        refine (EReal.mul_ne_bot ((w j : ℝ) : EReal)
          (ERealConvex.fenchelConjugate (f (idx j)) (xStar j))).2 ?_
        refine ⟨?_, ?_, ?_, ?_⟩
        · left
          exact EReal.coe_ne_bot _
        · right
          exact hConjNeBot j
        · left
          exact EReal.coe_ne_top _
        · left
          exact (EReal.coe_nonneg).2 (hw_nonneg j)
      calc
        (((x ⬝ᵥ (w j • xStar j) : ℝ) : EReal)) ≤
            ERealConvex.fenchelConjugate gj (w j • xStar j) + gj x := by
              exact (EReal.sub_le_iff_le_add (Or.inl hgj_ne_bot) (Or.inr hconj_ne_bot)).1 hbasic
        _ = gj x + ERealConvex.fenchelConjugate gj (w j • xStar j) := by
              rw [add_comm]
    simpa [gj, hEval, add_comm, add_left_comm, add_assoc] using hbasic'
  have hsum_terms :
      (∑ j : Fin m, (((x ⬝ᵥ (w j • xStar j) : ℝ) : EReal))) ≤
        ∑ j : Fin m,
          (((w j : ℝ) : EReal) * f (idx j) x +
            ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j)) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact hterm j
  have hsum_nonneg :
      (0 : EReal) ≤
        (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) + obj := by
    have hsum_dot_real' :
        ∑ j : Fin m, w j * (x ⬝ᵥ xStar j) = 0 := by
      simpa [dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hsum_dot_real
    have hleft_zero :
        (∑ j : Fin m, ((w j : ℝ) : EReal) * (((x ⬝ᵥ xStar j : ℝ) : EReal))) = (0 : EReal) := by
      calc
        (∑ j : Fin m, ((w j : ℝ) : EReal) * (((x ⬝ᵥ xStar j : ℝ) : EReal))) =
            ∑ j : Fin m, (((w j * (x ⬝ᵥ xStar j) : ℝ) : EReal)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp [EReal.coe_mul]
        _ = (((∑ j : Fin m, w j * (x ⬝ᵥ xStar j) : ℝ) : ℝ) : EReal) := by
          symm
          exact ereal_coe_sum
            (s := (Finset.univ : Finset (Fin m))) (φ := fun j : Fin m => w j * (x ⬝ᵥ xStar j))
        _ = (0 : EReal) := by
          exact_mod_cast hsum_dot_real'
    have hsum_rhs :
        (∑ j : Fin m,
            (((w j : ℝ) : EReal) * f (idx j) x +
              ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j))) =
          (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) + obj := by
      calc
        (∑ j : Fin m,
            (((w j : ℝ) : EReal) * f (idx j) x +
              ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j))) =
            (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) +
              ∑ j : Fin m, ((w j : ℝ) : EReal) * ERealConvex.fenchelConjugate (f (idx j)) (xStar j) := by
          simp [Finset.sum_add_distrib]
        _ = (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) + obj := by
          simp [obj]
    have hsum_terms' :
        (∑ j : Fin m, ((w j : ℝ) : EReal) * (((x ⬝ᵥ xStar j : ℝ) : EReal))) ≤
          (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) + obj := by
      calc
        (∑ j : Fin m, ((w j : ℝ) : EReal) * (((x ⬝ᵥ xStar j : ℝ) : EReal))) =
            (∑ j : Fin m, (((x ⬝ᵥ (w j • xStar j) : ℝ) : EReal))) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [dotProduct_smul, smul_eq_mul, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) + obj := by
              simpa [hsum_rhs] using hsum_terms
    simpa [hleft_zero] using hsum_terms'
  have hmargin :
      (-obj : EReal) ≤ ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
    have hsum_nonneg' :
        (0 : EReal) ≤ (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) + obj := by
      simpa [add_comm, add_left_comm, add_assoc] using hsum_nonneg
    have hsub :
        ((0 : EReal) - obj) ≤ ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
      exact
        (EReal.sub_le_iff_le_add
          (a := (0 : EReal))
          (b := obj)
          (c := ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x)
          (Or.inl hObjNeBot)
          (Or.inl hObjNeTop)).2 hsum_nonneg'
    simpa using hsub
  have hε_eq : ((ε : ℝ) : EReal) = -obj := by
    simp [ε, EReal.coe_toReal hObjNeTop hObjNeBot]
  simpa [hε_eq] using hmargin

/-- A negative value at zero of the convex hull of the Fenchel conjugates yields a uniform positive weighted-sum margin using at most `n + 1` terms, with repeated indices allowed. -/
theorem sparseMargin_of_convexHull_conjugates_lt_zero
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hHullZeroNeg :
      convexHullFunctionFamily (fun i : I => ERealConvex.fenchelConjugate (f i)) 0 < (0 : EReal)) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → I, ∃ w : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ w j) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ,
              ((ε : ℝ) : EReal) ≤
                ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
  rcases
      exists_sparse_conjugate_origin_witness
        f hfProper hHullZeroNeg with
    ⟨m, hm, idx, xStar, w, hw, hwnz, hx0, _hAff, hObjNeg⟩
  rcases
      margin_of_conjugate_origin_witness
        f hfProper idx xStar w hw hwnz hx0 hObjNeg with
    ⟨ε, hε, hmargin⟩
  exact ⟨m, hm, idx, w, hw.1, ε, hε, hmargin⟩

/-- For an infeasible nonempty family of closed proper convex functions on the whole coordinate space
with no common nonzero nonincreasing recession direction, a positive uniform weighted-sum margin
has at most the dimension plus one nonzero coefficients. The construction uses the negative value
at zero of the convex hull of the conjugates. -/
theorem exists_boundedFinsuppMargin_univ
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ (Set.univ : Set (Fin n → ℝ)) ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, ∀ i : I, f i x ≤ (0 : EReal)) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ,
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  have hHullZeroNeg :
      convexHullFunctionFamily (fun i : I => ERealConvex.fenchelConjugate (f i)) 0 < (0 : EReal) :=
    convexHull_conjugates_zero_lt_zero
      f hfProper hfClosed hNoCommonRecession hInonempty hNotPrimal
  rcases
      sparseMargin_of_convexHull_conjugates_lt_zero
        f hfProper hHullZeroNeg with
    ⟨m, hm, idx, w, hw, ε, hε, hmargin⟩
  exact
    boundedFinsuppMargin_of_indexedMargin_univ
      (f := f) ⟨m, hm, idx, w, hw, ε, hε, hmargin⟩

/-- Project the sparse witness produced on the augmented index type `Option I`
(with the extended indicator of `C` at `none`) back to the original family indexed by `I`. -/
private theorem boundedFinsuppMargin_of_indicator_augmentation
    {n : ℕ} {I : Type*}
    [DecidableEq I]
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hAug :
      ∃ lamAug : Option I →₀ ℝ,
        (∀ j : Option I, 0 ≤ lamAug j) ∧
          lamAug.support.card ≤ n + 1 ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ,
                ((ε : ℝ) : EReal) ≤
                  Finset.sum lamAug.support (fun j =>
                    ((lamAug j : ℝ) : EReal) *
                      ((match j with
                      | none => extendedIndicator C
                      | some i => f i) x))) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  rcases hAug with ⟨lamAug, hlamAug_nonneg, hcardAug, ε, hε, hmarginAug⟩
  let fAug : Option I → (Fin n → ℝ) → EReal := fun j =>
    match j with
    | none => extendedIndicator C
    | some i => f i
  let lamCore : Option I →₀ ℝ := lamAug.erase none
  let someEmb : I ↪ Option I := ⟨Option.some, by intro a b h; cases h; rfl⟩
  let lam : I →₀ ℝ := Finsupp.comapDomain Option.some lamCore someEmb.injective.injOn
  refine ⟨lam, ?_, ?_, ε, hε, ?_⟩
  · intro i
    have : lam i = lamAug (some i) := by
      simp [lam, lamCore]
    simpa [this] using hlamAug_nonneg (some i)
  · have hsubRange : ↑lamCore.support ⊆ Set.range (Option.some : I → Option I) := by
      intro j hj
      cases j with
      | none =>
          have : False := by
            simpa [lamCore, Finsupp.support_erase] using hj
          exact False.elim this
      | some i =>
          exact ⟨i, rfl⟩
    have hemb :
        Finsupp.embDomain someEmb lam = lamCore := by
      exact Finsupp.embDomain_comapDomain (f := someEmb) (g := lamCore) hsubRange
    have hsupportMap : lam.support.map someEmb = lamCore.support := by
      simpa [Finsupp.support_embDomain] using congrArg Finsupp.support hemb
    have hcardEq : lam.support.card = lamCore.support.card := by
      simpa using congrArg Finset.card hsupportMap
    calc
      lam.support.card = lamCore.support.card := hcardEq
      _ ≤ lamAug.support.card := by
        simpa [lamCore, Finsupp.support_erase] using
          (Finset.card_erase_le (a := none) (s := lamAug.support))
      _ ≤ n + 1 := hcardAug
  · intro x hxC
    have hIndicatorZero : fAug none x = (0 : EReal) := by
      simp [fAug, extendedIndicator, hxC]
    have hsubRange : ↑lamCore.support ⊆ Set.range (Option.some : I → Option I) := by
      intro j hj
      cases j with
      | none =>
          have : False := by
            simpa [lamCore, Finsupp.support_erase] using hj
          exact False.elim this
      | some i =>
          exact ⟨i, rfl⟩
    have hBij :
        Set.BijOn (Option.some : I → Option I)
          ((Option.some : I → Option I) ⁻¹' ↑lamCore.support)
          ↑lamCore.support := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        exact hi
      · exact someEmb.injective.injOn
      · intro j hj
        rcases hsubRange hj with ⟨i, rfl⟩
        exact ⟨i, hj, rfl⟩
    have hsumProj :
        Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) =
          Finset.sum lamCore.support (fun j => ((lamCore j : ℝ) : EReal) * fAug j x) := by
      change lam.sum (fun i a => ((a : ℝ) : EReal) * f i x) =
        lamCore.sum (fun j a => ((a : ℝ) : EReal) * fAug j x)
      exact Finsupp.sum_comapDomain Option.some lamCore
        (fun j a => ((a : ℝ) : EReal) * fAug j x) hBij
    have hcoreEqAug :
        ∀ j : Option I,
          ((lamCore j : ℝ) : EReal) * fAug j x =
            ((lamAug j : ℝ) : EReal) * fAug j x := by
      intro j
      cases j with
      | none =>
          simp [lamCore, hIndicatorZero]
      | some i =>
          simp [lamCore]
    have hsumErase :
        Finset.sum lamCore.support (fun j => ((lamCore j : ℝ) : EReal) * fAug j x) =
          Finset.sum lamAug.support (fun j => ((lamAug j : ℝ) : EReal) * fAug j x) := by
      by_cases hnone : none ∈ lamAug.support
      · calc
          Finset.sum lamCore.support (fun j => ((lamCore j : ℝ) : EReal) * fAug j x) =
              Finset.sum (lamAug.support.erase none)
                (fun j => ((lamAug j : ℝ) : EReal) * fAug j x) := by
                  rw [show lamCore.support = lamAug.support.erase none by
                    simp [lamCore, Finsupp.support_erase]]
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  exact hcoreEqAug j
          _ = ((lamAug none : ℝ) : EReal) * fAug none x +
                Finset.sum (lamAug.support.erase none)
                  (fun j => ((lamAug j : ℝ) : EReal) * fAug j x) := by
                  simp [hIndicatorZero]
          _ = Finset.sum lamAug.support
                (fun j => ((lamAug j : ℝ) : EReal) * fAug j x) := by
                  exact Finset.add_sum_erase
                    (s := lamAug.support)
                    (a := none)
                    (f := fun j => ((lamAug j : ℝ) : EReal) * fAug j x)
                    hnone
      · have hEraseEq : lamCore = lamAug := by
          exact Finsupp.erase_of_notMem_support hnone
        simpa [hEraseEq]
    have hsumAugMatch :
        Finset.sum lamAug.support (fun j =>
          ((lamAug j : ℝ) : EReal) *
            ((match j with
            | none => extendedIndicator C
            | some i => f i) x)) =
          Finset.sum lamAug.support (fun j => ((lamAug j : ℝ) : EReal) * fAug j x) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      cases j <;> rfl
    calc
      ((ε : ℝ) : EReal) ≤
          Finset.sum lamAug.support (fun j =>
            ((lamAug j : ℝ) : EReal) *
              ((match j with
              | none => extendedIndicator C
              | some i => f i) x)) :=
        hmarginAug x
      _ = Finset.sum lamAug.support (fun j => ((lamAug j : ℝ) : EReal) * fAug j x) :=
        hsumAugMatch
      _ = Finset.sum lamCore.support (fun j => ((lamCore j : ℝ) : EReal) * fAug j x) :=
        hsumErase.symm
      _ = Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) :=
        hsumProj.symm

/-- An infeasible family of closed proper convex constraints on a nonempty closed convex set, with no
common nonzero nonincreasing recession direction in the set, admits a positive uniform margin with
at most the dimension plus one nonzero weights. The indicator of the set gives a whole-space
system, and its coefficient can be removed on the set. -/
theorem exists_boundedFinsuppMargin_of_infeasible
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal)) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  classical
  let fAug : Option I → (Fin n → ℝ) → EReal := fun j =>
    match j with
    | none => extendedIndicator C
    | some i => f i
  have hfAugProper :
      ∀ j : Option I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fAug j) := by
    intro j
    cases j with
    | none =>
        simpa [fAug] using
          (properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty
            (C := C) hCconvex hCnonempty)
    | some i =>
        simpa [fAug] using hfProper i
  have hfAugClosed :
      ∀ j : Option I, IsClosed {p : (Fin n → ℝ) × ℝ | fAug j p.1 ≤ (p.2 : EReal)} := by
    intro j
    cases j with
    | none =>
        simpa [fAug] using
          isClosed_realEpigraph_extendedIndicator C hCclosed
    | some i =>
        simpa [fAug] using hfClosed i
  have hNoCommonRecessionAug :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ (Set.univ : Set (Fin n → ℝ)) ∧
        (∀ j : Option I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → fAug j (x + t • d) ≤ fAug j x) := by
    intro hBad
    rcases hBad with ⟨d, hdne, _hdUniv, hmonoAug⟩
    have hdC : d ∈ Set.rayRecessionCone ℝ C := by
      apply Set.mem_rayRecessionCone_iff_extendedIndicator_ray_le.mpr
      intro x t ht
      simpa [fAug] using hmonoAug none x t ht
    apply hNoCommonRecession
    refine ⟨d, hdne, hdC, ?_⟩
    intro i x t ht
    simpa [fAug] using hmonoAug (some i) x t ht
  have hNotPrimalAug :
      ¬ ∃ x : Fin n → ℝ, ∀ j : Option I, fAug j x ≤ (0 : EReal) := by
    intro hBad
    rcases hBad with ⟨x, hxAll⟩
    have hxC : x ∈ C := by
      by_cases hx : x ∈ C
      · exact hx
      · have : (⊤ : EReal) ≤ (0 : EReal) := by
          simpa [fAug, extendedIndicator, hx] using hxAll none
        exact False.elim ((not_top_le_coe 0) this)
    exact hNotPrimal ⟨x, hxC, by
      intro i
      simpa [fAug] using hxAll (some i)⟩
  have hAug :
      ∃ lamAug : Option I →₀ ℝ,
        (∀ j : Option I, 0 ≤ lamAug j) ∧
          lamAug.support.card ≤ n + 1 ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ,
                ((ε : ℝ) : EReal) ≤
                  Finset.sum lamAug.support (fun j =>
                    ((lamAug j : ℝ) : EReal) *
                      ((match j with
                      | none => extendedIndicator C
                      | some i => f i) x)) := by
    let hAugRaw :=
      exists_boundedFinsuppMargin_univ
        fAug hfAugProper hfAugClosed hNoCommonRecessionAug
        (by
          intro hEmpty
          exact hEmpty.false none)
        hNotPrimalAug
    dsimp [fAug] at hAugRaw
    exact hAugRaw
  exact
    boundedFinsuppMargin_of_indicator_augmentation
      C f hAug

/-- Forget the support-cardinality bound of a finitely supported margin certificate
while retaining the nonnegative weights and uniform positive lower bound over `C`. -/
theorem finsuppMargin_of_boundedFinsuppMargin
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hDualSparse :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          lam.support.card ≤ n + 1 ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ, x ∈ C →
                ((ε : ℝ) : EReal) ≤
                  Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ x : Fin n → ℝ, x ∈ C →
            ((ε : ℝ) : EReal) ≤
              Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  rcases hDualSparse with ⟨lam, hlamNonneg, _hcard, ε, hε, hmargin⟩
  exact ⟨lam, hlamNonneg, ε, hε, hmargin⟩

/-- Convert a support-bounded `Finsupp` margin certificate into a
finite-index certificate with injective indexing and the same `m ≤ n + 1` bound. -/
theorem sparseFiniteMargin_of_boundedFinsuppMargin
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hDualSparse :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          lam.support.card ≤ n + 1 ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ, x ∈ C →
                ((ε : ℝ) : EReal) ≤
                  Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → I, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ w j) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
  classical
  rcases hDualSparse with ⟨lam, hlamNonneg, hcard_le, ε, hε, hmargin⟩
  let s : Finset I := lam.support
  let m : ℕ := s.card
  let e : s ≃ Fin m := Finset.equivFin s
  let idx : Fin m → I := fun j => (e.symm j : I)
  let w : Fin m → ℝ := fun j => lam (idx j)
  -- The cardinal bound transfers directly from `lam.support.card`.
  have hm_le : m ≤ n + 1 := by
    simpa [m, s] using hcard_le
  -- The reindexing map through `e.symm` is injective.
  have hidx : Function.Injective idx := by
    intro j1 j2 hEq
    have hSubtypeEq : e.symm j1 = e.symm j2 := by
      exact Subtype.ext hEq
    exact e.symm.injective hSubtypeEq
  -- Nonnegativity is preserved by transport of coefficients.
  have hwNonneg : ∀ j : Fin m, 0 ≤ w j := by
    intro j
    exact hlamNonneg (idx j)
  refine ⟨m, hm_le, idx, hidx, w, hwNonneg, ε, hε, ?_⟩
  intro x hxC
  -- Reindex the support sum via the equivalence `Fin m ≃ lam.support`.
  have hsumEq :
      (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) =
        Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
    calc
      (∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) =
          ∑ j : Fin m, ((lam (idx j) : ℝ) : EReal) * f (idx j) x := by
            simp [w]
      _ = ∑ i : s, ((lam i : ℝ) : EReal) * f i x := by
            refine (Fintype.sum_equiv e.symm
              (fun j : Fin m => ((lam (idx j) : ℝ) : EReal) * f (idx j) x)
              (fun i : s => ((lam i : ℝ) : EReal) * f i x) ?_)
            intro j
            simp [idx]
      _ = Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
            simpa using
              (Finset.sum_attach s (fun i : I => ((lam i : ℝ) : EReal) * f i x))
  -- The margin inequality is preserved by the same reindexing identity.
  have hmarginOnSupport :
      ((ε : ℝ) : EReal) ≤ Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
    simpa [s] using hmargin x hxC
  calc
    ((ε : ℝ) : EReal) ≤ Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) :=
      hmarginOnSupport
    _ = ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := hsumEq.symm

/-- One sparse `Finsupp` dual-margin witness can be projected to
both downstream dual formats used later in this section (finite/injective and plain `Finsupp`). -/
theorem finiteAndFinsuppMargin_of_boundedFinsuppMargin
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hDualSparse :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          lam.support.card ≤ n + 1 ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ, x ∈ C →
                ((ε : ℝ) : EReal) ≤
                  Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    (∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → I, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ w j) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x) ∧
      (∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) := by
  -- bundle the two already-proved algebraic projections of the same
  -- sparse witness so later `¬primal` lemmas do not duplicate this split.
  constructor
  · exact sparseFiniteMargin_of_boundedFinsuppMargin C f hDualSparse
  · exact finsuppMargin_of_boundedFinsuppMargin C f hDualSparse

/-- An infeasible family of closed proper convex constraints on a nonempty closed convex set with no
common nonzero nonincreasing recession direction admits a positive uniform margin from at most the
dimension plus one distinct members. -/
theorem exists_sparseFiniteMargin_of_infeasible {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal)) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → I, Function.Injective idx ∧ ∃ w : Fin m → ℝ,
        (∀ j : Fin m, 0 ≤ w j) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j) x := by
  -- Convert the support-bounded certificate into an injective enumeration.
  have hDualSparse :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          lam.support.card ≤ n + 1 ∧
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x : Fin n → ℝ, x ∈ C →
                ((ε : ℝ) : EReal) ≤
                  Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
    -- consume the dedicated bridge helper and keep this lemma focused
    -- on finite/injective reindexing and coefficient transport.
    exact exists_boundedFinsuppMargin_of_infeasible
      C hCnonempty hCclosed hCconvex f hfProper hfClosed hNoCommonRecession hInonempty hNotPrimal
  -- project the sparse witness through the shared dual-format bundle and
  -- keep this lemma focused on extracting the finite/injective branch.
  exact (finiteAndFinsuppMargin_of_boundedFinsuppMargin
    C f hDualSparse).1

/-- An infeasible nonempty family of closed proper convex functions has a finitely supported
nonnegative certificate with a uniform positive margin on a nonempty closed convex set `C`,
provided no nonzero recession direction of `C` is nonincreasing for every function. -/
theorem exists_finsuppMargin_of_infeasible {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal)) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ x : Fin n → ℝ, x ∈ C →
            ((ε : ℝ) : EReal) ≤
              Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  exact finsuppMargin_of_boundedFinsuppMargin C f
    (exists_boundedFinsuppMargin_of_infeasible C hCnonempty hCclosed hCconvex f
      hfProper hfClosed hNoCommonRecession hInonempty hNotPrimal)

/-- For a nonempty family of closed proper convex functions on real coordinate space, a
finitely supported positive margin certificate on a closed convex set `C` yields one with
at most `n + 1` nonzero weights, provided no nonzero recession direction of `C` is
nonincreasing for every function. -/
theorem boundedFinsuppMargin_of_finsuppMargin {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hInonempty : ¬ IsEmpty I)
    (hDual :
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  by_cases hCnonempty : C.Nonempty
  · exact exists_boundedFinsuppMargin_of_infeasible C hCnonempty hCclosed hCconvex f
      hfProper hfClosed hNoCommonRecession hInonempty
      (fun hPrimal => no_positiveMargin_of_feasible C f hPrimal hDual)
  · refine ⟨0, ?_, ?_, 1, by norm_num, ?_⟩
    · intro i
      simp
    · simp
    · intro x hxC
      exact (hCnonempty ⟨x, hxC⟩).elim

/-- Let `fᵢ` (`i ∈ I`) be closed proper convex functions on `ℝⁿ`, and let
`C ⊆ ℝⁿ` be nonempty, closed, and convex. Assume there is no nonzero vector that is
simultaneously a recession direction of `C` and of every `fᵢ`. Then exactly one of:
(a) there exists `x ∈ C` such that `fᵢ(x) ≤ 0` for all `i ∈ I`;
(b) there exist nonnegative multipliers with finite support and some `ε > 0` such that
`∑ λᵢ fᵢ(x) ≥ ε` for all `x ∈ C`.
Moreover, whenever (b) holds, the multipliers can be chosen with at most `n + 1`
nonzero entries. -/
theorem xor_feasible_finsuppMargin {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x)) :
    let primalAlt : Prop :=
      ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal)
    let dualAlt : Prop :=
      ∃ lam : I →₀ ℝ,
        (∀ i : I, 0 ≤ lam i) ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)
    Xor primalAlt dualAlt ∧
      (dualAlt →
        ∃ lam : I →₀ ℝ,
          (∀ i : I, 0 ≤ lam i) ∧
            lam.support.card ≤ n + 1 ∧
              ∃ ε : ℝ, 0 < ε ∧
                ∀ x : Fin n → ℝ, x ∈ C →
                  ((ε : ℝ) : EReal) ≤
                    Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) := by
  dsimp
  by_cases hI : IsEmpty I
  · have hNoDual := no_positiveMargin_of_isEmpty C hCnonempty f hI
    exact ⟨xor_def.mpr (Or.inl ⟨feasible_of_isEmpty C hCnonempty f hI, hNoDual⟩),
      fun hDual => (hNoDual hDual).elim⟩
  · refine ⟨?_, boundedFinsuppMargin_of_finsuppMargin C hCclosed hCconvex f
      hfProper hfClosed hNoCommonRecession hI⟩
    rw [xor_def]
    by_cases hPrimal : ∃ x ∈ C, ∀ i, f i x ≤ (0 : EReal)
    · exact Or.inl ⟨hPrimal, no_positiveMargin_of_feasible C f hPrimal⟩
    · exact Or.inr ⟨exists_finsuppMargin_of_infeasible C hCnonempty hCclosed hCconvex f
        hfProper hfClosed hNoCommonRecession hI hPrimal, hPrimal⟩

/-- Infeasibility on a nonempty closed convex set `C` yields a uniform positive margin with
at most `n + 1` nonzero nonnegative weights for a family of closed proper convex functions,
if no nonzero recession direction of `C` is nonincreasing for every function. -/
theorem exists_boundedFinsuppMargin_of_not_feasible
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hNotPrimal :
      ¬ ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal)) :
    ∃ lam : I →₀ ℝ,
      (∀ i : I, 0 ≤ lam i) ∧
        lam.support.card ≤ n + 1 ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ x : Fin n → ℝ, x ∈ C →
              ((ε : ℝ) : EReal) ≤
                Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x) := by
  have hI : ¬ IsEmpty I := fun hEmpty =>
    hNotPrimal (feasible_of_isEmpty C hCnonempty f hEmpty)
  exact exists_boundedFinsuppMargin_of_infeasible C hCnonempty hCclosed hCconvex f
    hfProper hfClosed hNoCommonRecession hI hNotPrimal

/-- The scaled parameter `ε / (σ + 1)` is positive and gives
`(ε / (σ + 1)) * σ < ε` when `ε > 0` and `σ ≥ 0`. -/
private theorem scaledTolerance_pos_and_mul_lt
    (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 ≤ σ) :
    0 < ε / (σ + 1) ∧ (ε / (σ + 1)) * σ < ε := by
  -- Positivity comes from dividing by a strictly positive denominator.
  have hσPlusOnePos : 0 < σ + 1 := by
    linarith
  have hScaledPos : 0 < ε / (σ + 1) := div_pos hε hσPlusOnePos
  -- Show `σ / (σ + 1) < 1`, then multiply by `ε > 0`.
  have hRatioLtOne : σ / (σ + 1) < 1 := by
    have hRatioEq : σ / (σ + 1) = 1 - 1 / (σ + 1) := by
      field_simp [hσPlusOnePos.ne']
      ring
    have hInvPos : 0 < 1 / (σ + 1) := one_div_pos.mpr hσPlusOnePos
    rw [hRatioEq]
    linarith
  have hσPlusOneNe : σ + 1 ≠ 0 := by
    linarith
  have hRearrange : (ε / (σ + 1)) * σ = ε * (σ / (σ + 1)) := by
    field_simp [hσPlusOneNe]
  have hMulOne : ε * 1 = ε := by
    ring
  have hScaledMulLt : (ε / (σ + 1)) * σ < ε := by
    calc
      (ε / (σ + 1)) * σ = ε * (σ / (σ + 1)) := hRearrange
      _ < ε * 1 := mul_lt_mul_of_pos_left hRatioLtOne hε
      _ = ε := hMulOne
  exact ⟨hScaledPos, hScaledMulLt⟩

/-- A finite weighted extended-real sum with nonnegative weights is bounded by the
corresponding real weighted sum of any uniform real upper bound. -/
private theorem weightedSum_le_real_bound
    {I : Type*}
    (s : Finset I)
    (w : I → ℝ)
    (g : I → EReal)
    (δ : ℝ)
    (hw : ∀ i : I, 0 ≤ w i)
    (hg : ∀ i : I, i ∈ s → g i ≤ (δ : EReal)) :
    Finset.sum s (fun i => ((w i : ℝ) : EReal) * g i) ≤
      ((Finset.sum s (fun i => w i * δ) : ℝ) : EReal) := by
  classical
  -- Apply coordinatewise monotonicity under nonnegative multipliers.
  have hsumLe :
      Finset.sum s (fun i => ((w i : ℝ) : EReal) * g i) ≤
        Finset.sum s (fun i => ((w i : ℝ) : EReal) * ((δ : ℝ) : EReal)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hwiNonneg : (0 : EReal) ≤ ((w i : ℝ) : EReal) := by
      exact_mod_cast hw i
    exact mul_le_mul_of_nonneg_left (hg i hi) hwiNonneg
  -- Rewrite the right sum as a real weighted sum, coerced to `EReal`.
  have hsumConst :
      Finset.sum s (fun i => ((w i : ℝ) : EReal) * ((δ : ℝ) : EReal)) =
        ((Finset.sum s (fun i => w i * δ) : ℝ) : EReal) := by
    simp only [ereal_coe_sum, EReal.coe_mul]
  calc
    Finset.sum s (fun i => ((w i : ℝ) : EReal) * g i) ≤
        Finset.sum s (fun i => ((w i : ℝ) : EReal) * ((δ : ℝ) : EReal)) :=
      hsumLe
    _ = ((Finset.sum s (fun i => w i * δ) : ℝ) : EReal) := hsumConst

/-- A uniform positive weighted margin on `C` with at most `n + 1` nonzero nonnegative
weights contradicts strict feasibility at every positive tolerance for all subfamilies
of at most `n + 1` inequalities. -/
theorem false_of_boundedFinsuppMargin_of_small_strict
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (f : I → (Fin n → ℝ) → EReal)
    (hFiniteSubsystemStrictFeasible :
      ∀ ε : ℝ, 0 < ε →
        ∀ s : Finset I, s.card ≤ n + 1 →
          ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i ∈ s, f i x < (ε : EReal))
    (lam : I →₀ ℝ)
    (hlamNonneg : ∀ i : I, 0 ≤ lam i)
    (hcard : lam.support.card ≤ n + 1)
    (ε : ℝ)
    (hε : 0 < ε)
    (hmargin :
      ∀ x : Fin n → ℝ, x ∈ C →
        ((ε : ℝ) : EReal) ≤
          Finset.sum lam.support (fun i => ((lam i : ℝ) : EReal) * f i x)) :
    False := by
  classical
  let s : Finset I := lam.support
  let σ : ℝ := Finset.sum s (fun i => lam i)
  let δ : ℝ := ε / (σ + 1)
  -- The support-sum `σ` is nonnegative because all coefficients are nonnegative.
  have hσNonneg : 0 ≤ σ := by
    dsimp [σ]
    refine Finset.sum_nonneg ?_
    intro i hi
    exact hlamNonneg i
  -- Use the scaled parameter `δ` so the weighted upper bound falls strictly below `ε`.
  have hScaled :=
    scaledTolerance_pos_and_mul_lt ε σ hε hσNonneg
  have hδPos : 0 < δ := by
    simpa [δ] using hScaled.1
  have hδσLt : δ * σ < ε := by
    simpa [δ] using hScaled.2
  have hsCard : s.card ≤ n + 1 := by
    simpa [s] using hcard
  -- Apply strict feasibility to the support set `s`.
  rcases hFiniteSubsystemStrictFeasible δ hδPos s hsCard with ⟨x, hxC, hxStrict⟩
  have hPointwiseLe : ∀ i : I, i ∈ s → f i x ≤ (δ : EReal) := by
    intro i hi
    exact le_of_lt (hxStrict i hi)
  -- Upper-bound the weighted sum at this witness point by `∑ (lam i * δ)`.
  have hWeightedLe :
      Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) ≤
        ((Finset.sum s (fun i => lam i * δ) : ℝ) : EReal) :=
    weightedSum_le_real_bound s lam (fun i => f i x) δ
      hlamNonneg hPointwiseLe
  have hSumMulEq : Finset.sum s (fun i => lam i * δ) = σ * δ := by
    dsimp [σ]
    simp [Finset.sum_mul]
  have hσδLt : σ * δ < ε := by
    simpa [mul_comm] using hδσLt
  have hSumLt : Finset.sum s (fun i => lam i * δ) < ε := by
    simpa [hSumMulEq] using hσδLt
  have hSumLtEReal :
      ((Finset.sum s (fun i => lam i * δ) : ℝ) : EReal) < (ε : EReal) :=
    EReal.coe_lt_coe_iff.mpr hSumLt
  have hWeightedLt :
      Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) < (ε : EReal) :=
    lt_of_le_of_lt hWeightedLe hSumLtEReal
  -- This contradicts the dual margin lower bound evaluated at the same witness.
  have hMarginAtX :
      ((ε : ℝ) : EReal) ≤
        Finset.sum s (fun i => ((lam i : ℝ) : EReal) * f i x) := by
    simpa [s] using hmargin x hxC
  exact (not_lt_of_ge hMarginAtX) hWeightedLt

/-- Let `fᵢ` (`i ∈ I`) be closed proper convex functions on `ℝⁿ`, and let
`C ⊆ ℝⁿ` be nonempty, closed, and convex. Assume there is no nonzero vector that is
simultaneously a recession direction of `C` and of every `fᵢ`. If for every `ε > 0` and
every finite index set `s` with `s.card ≤ n + 1` there exists `x ∈ C` such that
`fᵢ(x) < ε` for all `i ∈ s`, then there exists `x ∈ C` such that `fᵢ(x) ≤ 0` for all
`i ∈ I`. -/
theorem feasible_of_small_subfamilies_strict
    {n : ℕ} {I : Type*}
    (C : Set (Fin n → ℝ))
    (hCnonempty : C.Nonempty)
    (hCclosed : IsClosed C)
    (hCconvex : Convex ℝ C)
    (f : I → (Fin n → ℝ) → EReal)
    (hfProper : ∀ i : I, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hfClosed : ∀ i : I, IsClosed {p : (Fin n → ℝ) × ℝ | f i p.1 ≤ (p.2 : EReal)})
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ Set.rayRecessionCone ℝ C ∧
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x))
    (hFiniteSubsystemStrictFeasible :
      ∀ ε : ℝ, 0 < ε →
        ∀ s : Finset I, s.card ≤ n + 1 →
          ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i ∈ s, f i x < (ε : EReal)) :
    ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ i : I, f i x ≤ (0 : EReal) := by
  -- Argue by contradiction against the primal feasibility conclusion.
  by_contra hNotPrimal
  -- Extract a sparse dual margin witness from infeasibility.
  rcases exists_boundedFinsuppMargin_of_not_feasible
      C hCnonempty hCclosed hCconvex f hfProper hfClosed hNoCommonRecession hNotPrimal with
    ⟨lam, hlamNonneg, hcard, ε, hε, hmargin⟩
  -- The finite-subsystem strict-feasibility hypothesis contradicts that sparse dual witness.
  exact false_of_boundedFinsuppMargin_of_small_strict
    C f hFiniteSubsystemStrictFeasible lam hlamNonneg hcard ε hε hmargin

end ConvexInequality
