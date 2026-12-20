/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.Algebra.BigOperators.FiniteSum
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Finite separable sums of extended-real functions

A separable sum on a finite product adds the values of its coordinate
functions. The module gives conditions for the sum to inherit
properness, lower semicontinuity, and convexity. For proper summands
the effective domain on the finite `L²` product is the product of the
coordinate domains. Evaluating on the diagonal recovers the pointwise
finite sum of functions with a common domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 6
  and 11.
-/

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

section SeparableSum

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}

/-- The separable sum of a finite dependent family of extended-real-valued functions is the sum of their coordinate values. -/
def separableSum (f : ∀ i, E i → EReal) : ((i : ι) → E i) → EReal :=
  fun x ↦ ∑ i, f i (x i)

/-- Evaluating a separable sum gives the finite sum of the coordinate function values. -/
@[simp] theorem separableSum_apply (f : ∀ i, E i → EReal) (x : (i : ι) → E i) :
    separableSum f x = ∑ i, f i (x i) :=
  rfl

namespace PiLp

/-- The separable sum on a finite L² product evaluates the coordinate functions on the underlying dependent family. -/
abbrev separableSum (f : ∀ i, E i → EReal) : PiLp (2 : ENNReal) E → EReal :=
  fun x ↦ _root_.separableSum f x

/-- Evaluating the separable sum on a finite L² product gives the sum of its coordinate values. -/
@[simp] theorem separableSum_apply (f : ∀ i, E i → EReal) (x : PiLp (2 : ENNReal) E) :
    PiLp.separableSum f x = ∑ i, f i (x i) :=
  rfl

/-- Scaling a separable sum on a finite dependent `PiLp` product by a nonnegative
extended real `a ≠ ⊤` is equivalent to scaling each coordinate function by `a`. -/
theorem smul_separableSum (f : ∀ i, E i → EReal) (a : EReal) (ha : 0 ≤ a)
    (ha_top : a ≠ ⊤) :
    a • PiLp.separableSum f = PiLp.separableSum (fun i ↦ a • f i) := by
  funext x
  rw [Pi.smul_apply, PiLp.separableSum_apply, PiLp.separableSum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul]
  exact EReal.mul_finset_sum_of_nonneg_of_ne_top a ha ha_top Finset.univ (fun i ↦ f i (x i))

end PiLp

end SeparableSum

section FiniteSumDiagonal

variable {E : Type u}

/-- The pointwise finite sum of extended-real functions equals the separable sum evaluated on the diagonal map. -/
theorem finite_sum_objective_eq_separableSum_comp_const
    {p : ℕ} (g : Fin p → E → EReal) :
    finite_sum_objective g = separableSum g ∘ Function.const (Fin p) := by
  funext x
  simp [finite_sum_objective_apply, Function.comp_apply, separableSum_apply]

end FiniteSumDiagonal

section PiLpSeparableSumRegularity

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

namespace PiLp

/-- A separable sum on a finite L² product is proper whenever the same sum on the dependent product is proper. -/
instance instIsProperExtendedRealFunctionSeparableSum
    (f : ∀ i, E i → EReal) [IsProperExtendedRealFunction (_root_.separableSum f)] :
    IsProperExtendedRealFunction (PiLp.separableSum f) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_proper : IsProperExtendedRealFunction (_root_.separableSum f) := inferInstance
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro z
    simpa [PiLp.separableSum, e] using hsum_proper.ne_bot (e z)
  · rcases hsum_proper.effective_domain_nonempty with ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    simpa [PiLp.separableSum, e, mem_effective_domain] using hz

/-- A separable sum on a finite L² product is lower semicontinuous whenever the same sum on the dependent product is lower semicontinuous. -/
instance instFactLowerSemicontinuousSeparableSum
    (f : ∀ i, E i → EReal) [Fact (LowerSemicontinuous (_root_.separableSum f))] :
    Fact (LowerSemicontinuous (PiLp.separableSum f)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_closed : LowerSemicontinuous (_root_.separableSum f) := Fact.out
  exact ⟨by
    simpa [Function.comp, PiLp.separableSum, e] using! hsum_closed.comp e.continuous⟩

/-- A separable sum on a finite L² product is convex whenever the same sum on the dependent product is convex. -/
instance instFactIsConvexFunctionSeparableSum
    (f : ∀ i, E i → EReal) [Fact (is_convex_function (_root_.separableSum f))] :
    Fact (is_convex_function (PiLp.separableSum f)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_convex : is_convex_function (_root_.separableSum f) := Fact.out
  exact ⟨by
    simpa [PiLp.separableSum, e] using
      is_convex_function_precompose_linearMap_add hsum_convex e.toLinearMap 0⟩

end PiLp

end PiLpSeparableSumRegularity

section SeparableSumProper

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/-- A finite separable sum is proper whenever every coordinate function is proper. -/
theorem separableSum_proper
    (f : ∀ i, E i → EReal)
    (hf_proper : ∀ i, IsProperExtendedRealFunction (f i)) :
    IsProperExtendedRealFunction (separableSum f) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    rw [separableSum_apply]
    exact finset_sum_ne_bot_of_forall_neBot (fun i (_ : Unit) ↦ f i (x i)) Finset.univ
      (fun i _ _ ↦ (hf_proper i).ne_bot (x i)) ()
  · let x : (i : ι) → E i := fun i ↦ Classical.choose (hf_proper i).effective_domain_nonempty
    have hx : ∀ i, x i ∈ effective_domain (f i) := by
      intro i
      exact Classical.choose_spec (hf_proper i).effective_domain_nonempty
    refine ⟨x, ?_⟩
    rw [mem_effective_domain, separableSum_apply]
    exact ereal_sum_lt_top Finset.univ (fun i ↦ f i (x i))
      (fun i _ ↦ mem_effective_domain.mp (hx i))

/-- A finite separable sum of proper coordinate functions is proper. -/
instance instIsProperExtendedRealFunctionSeparableSum
    (f : ∀ i, E i → EReal) [∀ i, IsProperExtendedRealFunction (f i)] :
    IsProperExtendedRealFunction (separableSum f) :=
  separableSum_proper f (fun i ↦ inferInstance)

end SeparableSumProper

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}

/-- A finite value of the block-separable regularizer forces each coordinate penalty to be finite.
-/
theorem block_mem_effective_domain_of_mem_separableSum_effective_domain
    (g : (i : ι) → Ei i → EReal)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) (i : ι) :
    x i ∈ effective_domain (g i) := by
  classical
  refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
  intro hgi_top
  have hrest_ne_bot :
      Finset.sum (Finset.univ.erase i) (fun j ↦ g j (x j)) ≠ ⊥ := by
    exact finset_sum_ne_bot_of_forall_neBot
      (fun j (_ : Unit) ↦ g j (x j)) (Finset.univ.erase i)
      (fun j _ _ ↦ (hg_proper j).ne_bot (x j)) ()
  have hsum :
      Finset.sum Finset.univ (fun j ↦ g j (x j)) =
        g i (x i) + Finset.sum (Finset.univ.erase i) (fun j ↦ g j (x j)) := by
    symm
    exact Finset.add_sum_erase Finset.univ (fun j ↦ g j (x j)) (Finset.mem_univ i)
  have hsum_eq_top : separableSum g x = ⊤ := by
    rw [separableSum_apply, hsum, hgi_top, EReal.top_add_of_ne_bot hrest_ne_bot]
  exact (lt_top_iff_ne_top.mp (mem_effective_domain.mp hx)) hsum_eq_top

/-- On the effective domain of a finite separable sum of proper functions, its value is the
real sum of the coordinate values, coerced to `EReal`. -/
theorem separableSum_eq_coe_sum_toReal_of_mem_effective_domain
    (g : (i : ι) → Ei i → EReal)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) :
    separableSum g x = ((∑ i, (g i (x i)).toReal : ℝ) : EReal) := by
  rw [separableSum_apply]
  calc
    ∑ i, g i (x i) = ∑ i, ((g i (x i)).toReal : EReal) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hi := block_mem_effective_domain_of_mem_separableSum_effective_domain g hg_proper hx i
      exact (EReal.coe_toReal (mem_effective_domain.mp hi).ne ((hg_proper i).ne_bot _)).symm
    _ = _ := ereal_sum_coe Finset.univ (fun i ↦ (g i (x i)).toReal)

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, TopologicalSpace (Ei i)]

/-- The block-separable regularizer `x ↦ ∑ i, g_i(x_i)` is lower semicontinuous when every block
penalty `g_i` is lower semicontinuous. -/
theorem separableSum_closed
    (g : (i : ι) → Ei i → EReal)
    (hg_closed : ∀ i, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (separableSum g) := by
  classical
  have hcoord :
      ∀ i, LowerSemicontinuous (fun x : ((j : ι) → Ei j) ↦ g i (x i)) := by
    intro i
    -- Each summand is the pullback of a block penalty along the `i`-th coordinate evaluation map.
    exact (hg_closed i).comp (continuous_apply i)
  -- Apply the `EReal`-specific finite-sum lemma to the coordinate summands.
  simpa [separableSum] using!
    lowerSemicontinuous_finset_sum_ereal
      (a := Finset.univ)
      (f := fun i ↦ fun x : ((j : ι) → Ei j) ↦ g i (x i))
      (fun i _ ↦ hcoord i)

/-- Coordinatewise lower semicontinuity induces lower semicontinuity of the separable sum. -/
instance instFactLowerSemicontinuousSeparableSum
    (g : (i : ι) → Ei i → EReal) [∀ i, Fact (LowerSemicontinuous (g i))] :
    Fact (LowerSemicontinuous (separableSum g)) :=
  ⟨separableSum_closed g (fun i ↦ (Fact.out : LowerSemicontinuous (g i)))⟩

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, AddCommMonoid (Ei i)] [∀ i, Module ℝ (Ei i)]

/-- The block-separable regularizer `x ↦ ∑ i, g_i(x_i)` is convex when every block penalty `g_i`
is proper and convex. -/
theorem separableSum_convex
    (g : (i : ι) → Ei i → EReal)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_convex : ∀ i, is_convex_function (g i)) :
    is_convex_function (separableSum g) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let G : Fin (Fintype.card ι) → ((i : ι) → Ei i) → EReal :=
    fun k x ↦ g (e.symm k) (x (e.symm k))
  let x0 : (i : ι) → Ei i := fun i ↦ Classical.choose (hg_proper i).effective_domain_nonempty
  have hx0 : ∀ i, x0 i ∈ effective_domain (g i) := by
    intro i
    exact Classical.choose_spec (hg_proper i).effective_domain_nonempty
  have hG_proper : ∀ k : Fin (Fintype.card ι), IsProperExtendedRealFunction (G k) := by
    intro k
    refine ⟨?_, ?_⟩
    · intro x
      simpa [G] using (hg_proper (e.symm k)).ne_bot (x (e.symm k))
    · refine ⟨x0, ?_⟩
      simpa [G] using hx0 (e.symm k)
  have hG : ∀ k : Fin (Fintype.card ι), is_convex_function (G k) := by
    intro k
    -- Each coordinate summand inherits convexity directly from the corresponding block penalty.
    -- Local instance justification (proof-local temporary data): hG_proper k provides properness of G k for the target use of is_convex_function_iff_segment_ineq.
    letI : IsProperExtendedRealFunction (G k) := hG_proper k
    -- Local instance justification (proof-local temporary data): hg_proper (e.symm k) provides coordinate properness for the source use of is_convex_function_iff_segment_ineq.
    letI : IsProperExtendedRealFunction (g (e.symm k)) := hg_proper (e.symm k)
    rw [is_convex_function_iff_segment_ineq]
    intro x hx y hy t ht
    simpa [G] using
      (is_convex_function_iff_segment_ineq (f := g (e.symm k))).1
        (hg_convex (e.symm k))
        (x (e.symm k))
        hx
        (y (e.symm k))
        hy
        ht
  have hsum :
      is_convex_function
        (fun x : ((i : ι) → Ei i) ↦
          ∑ k : Fin (Fintype.card ι), G k x) := by
    simpa using
      is_convex_function_finset_nonneg_weighted_sum
        (s := Finset.univ)
        (f := G)
        (fun k _ ↦ hG k)
        (fun k _ x ↦ (hG_proper k).ne_bot x)
        (fun _ ↦ (1 : NNReal))
  have hsum_eq :
      (fun x : ((i : ι) → Ei i) ↦
        ∑ k : Fin (Fintype.card ι), G k x) = separableSum g := by
    funext x
    -- Reindex the finite sum from `Fin (card ι)` back to the original block index type.
    simpa [G, e, separableSum] using
      (Fintype.sum_equiv e
        (fun i ↦ g i (x i))
        (fun k ↦ G k x)
        (fun i ↦ by
          simpa [G] using congrArg (fun j : ι ↦ g j (x j)) (e.left_inv i).symm)).symm
  simpa [hsum_eq] using hsum

/-- Proper convex coordinate functions induce convexity of the separable sum. -/
instance instFactIsConvexFunctionSeparableSum
    (g : (i : ι) → Ei i → EReal)
    [∀ i, IsProperExtendedRealFunction (g i)] [∀ i, Fact (is_convex_function (g i))] :
    Fact (is_convex_function (separableSum g)) :=
  ⟨separableSum_convex g
      (fun i ↦ (inferInstance : IsProperExtendedRealFunction (g i)))
      (fun i ↦ (Fact.out : is_convex_function (g i)))⟩

end

namespace PiLp

/-- For proper coordinate functions, a point lies in the effective domain of the separable sum
on the finite L² product exactly when every coordinate lies in its own effective domain. -/
theorem mem_effective_domain_separableSum_iff
    {ι : Type*} [Fintype ι] {E : ι → Type*} (g : ∀ i, E i → EReal)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {z : PiLp (2 : ENNReal) E} :
    z ∈ effective_domain (PiLp.separableSum g) ↔
      ∀ i, z i ∈ effective_domain (g i) := by
  constructor
  · intro hz i
    exact block_mem_effective_domain_of_mem_separableSum_effective_domain g hg_proper hz i
  · intro hz
    rw [mem_effective_domain, PiLp.separableSum_apply]
    exact ereal_sum_lt_top Finset.univ _ (fun i _ ↦ mem_effective_domain.mp (hz i))

/-- The effective domain of the separable sum of proper functions on a finite L² product
is the preimage of the Cartesian product of the component domains under the coordinate equivalence. -/
theorem effective_domain_separableSum_eq_preimage
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (g : ∀ i, E i → EReal) (hg_proper : ∀ i, IsProperExtendedRealFunction (g i)) :
    let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
    effective_domain (PiLp.separableSum g) =
      e ⁻¹' Set.pi Set.univ (fun i ↦ effective_domain (g i)) := by
  ext z
  rw [mem_effective_domain_separableSum_iff g hg_proper, Set.mem_preimage, Set.mem_univ_pi]
  rfl

end PiLp
