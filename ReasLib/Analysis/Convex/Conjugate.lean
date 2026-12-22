/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Convex.Conjugate.InnerProduct
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Data.EReal.Supremum
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.WithTop

/-!
# Fenchel conjugate

The Fenchel conjugate of an extended-real-valued function on a real vector space, together with
its primal realization on an inner product space.
-/

universe u

open InnerProductSpace (toDualMap)

@[expose] public section AlgebraicConjugate

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- The Fenchel conjugate of an extended-real-valued function `f` on a real module `E` with
additive commutative monoid structure sends an algebraic dual vector `y` to the supremum of
the affine functions `y x - f x` over all `x : E`. For proper convex `f`, this is the usual
Fenchel conjugate of convex analysis. -/
public noncomputable def conjugate_function (f : E → EReal) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup (Set.range fun x : E ↦ (y x : EReal) - f x)

/-- Over a real module `E` with additive commutative monoid structure, evaluating the Fenchel
conjugate of `f` at a dual vector `y` gives the supremum of `y x - f x` over all `x : E`. -/
public theorem conjugate_function_apply (f : E → EReal) (y : Module.Dual ℝ E) :
    conjugate_function f y = sSup (Set.range fun x : E ↦ (y x : EReal) - f x) :=
  rfl

/-- The value of the dual pairing minus the function value at any point is a lower bound for
the Fenchel conjugate at that dual functional. -/
public theorem sub_le_conjugate_function (f : E → EReal) (y : Module.Dual ℝ E) (x : E) :
    (y x : EReal) - f x ≤ conjugate_function f y := by
  rw [conjugate_function_apply]
  exact le_sSup (Set.mem_range_self x)

end AlgebraicConjugate

@[expose] public section Dual

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- For a proper extended-real-valued function, each affine perturbation
`(y x : EReal) - f x` stays away from `⊤`. -/
lemma affinePairingMinusValue_ne_top_of_proper
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (y : Module.Dual ℝ E) (x : E) :
    ((y x : EReal) - f x) ≠ ⊤ := by
  by_cases hfx_top : f x = ⊤
  · -- If `f x = ⊤`, the affine perturbation is `⊥`, so it certainly is not `⊤`.
    simp [hfx_top]
  · -- Otherwise `f x` is finite because properness already rules out `⊥`.
    lift f x to ℝ using ⟨hfx_top, hf_proper.ne_bot x⟩ with fx hfx
    simpa [← hfx, EReal.coe_sub] using (EReal.coe_ne_top (y x - fx))

/-- The Fenchel conjugate of a proper extended-real-valued function never takes the value `⊥`. -/
lemma conjugate_function_ne_bot_of_proper
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  rcases hf_proper.effective_domain_nonempty with ⟨z, hz⟩
  have hz_term : ((y z : EReal) - f z) ≤ conjugate_function f y := by
    -- Evaluate the defining supremum at one finite point in the effective domain.
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self z)
  have hfz_top : f z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
  lift f z to ℝ using ⟨hfz_top, hf_proper.ne_bot z⟩ with fz hfz
  have hz_term' : ((y z : EReal) - (fz : EReal)) ≤ conjugate_function f y := by
    simpa [← hfz] using hz_term
  have hz_term_ne_bot : ((y z : EReal) - f z) ≠ ⊥ := by
    -- The chosen affine perturbation is a finite real value after lifting `f z`.
    simpa [← hfz, EReal.coe_sub] using EReal.coe_ne_bot (y z - fz)
  -- One finite point in the supremum range prevents the conjugate from collapsing to `⊥`.
  exact bot_lt_iff_ne_bot.mp
    ((bot_lt_iff_ne_bot.mpr hz_term_ne_bot).trans_le (by simpa [← hfz] using hz_term'))

/-- The Fenchel biconjugate of an extended-real-valued function on a real vector space is its
twice-applied algebraic-dual conjugate restricted along the canonical double-dual evaluation. -/
public noncomputable def biconjugate_function (f : E → EReal) : E → EReal :=
  fun x ↦ conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x)

/-- Evaluating the Fenchel biconjugate at `x` gives the supremum of `y x` minus the conjugate
at `y` over all algebraic dual vectors `y`. -/
public theorem biconjugate_function_apply (f : E → EReal) (x : E) :
    biconjugate_function f x =
      sSup (Set.range fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y) :=
  by
    let g : Module.Dual ℝ E → EReal := conjugate_function f
    simpa [biconjugate_function, g] using
      conjugate_function_apply g (Module.Dual.eval ℝ E x)

/-- The algebraic-dual Fenchel biconjugate of an extended-real-valued function is pointwise
bounded above by the original function. -/
public theorem biconjugate_function_apply_le (f : E → EReal) (x : E) :
    biconjugate_function f x ≤ f x := by
  cases hfx : f x with
  | bot =>
      rw [biconjugate_function_apply]
      refine sSup_le fun z hz ↦ ?_
      rcases hz with ⟨y, rfl⟩
      have hx_top : (⊤ : EReal) ∈ Set.range fun z : E ↦ (y z : EReal) - f z := by
        refine ⟨x, ?_⟩
        simp [hfx, EReal.sub_bot (EReal.coe_ne_bot (y x))]
      have hy_top : conjugate_function f y = ⊤ := by
        rw [conjugate_function_apply]
        exact top_unique <| le_sSup hx_top
      simp [hy_top]
  | coe r =>
      rw [biconjugate_function_apply]
      refine sSup_le fun z hz ↦ ?_
      rcases hz with ⟨y, rfl⟩
      change (y x : EReal) - conjugate_function f y ≤ (r : EReal)
      rw [conjugate_function_apply]
      have hxy :
          (y x : EReal) - (r : EReal) ≤
            sSup (Set.range fun z : E ↦ (y z : EReal) - f z) := by
        refine le_sSup ?_
        refine ⟨x, ?_⟩
        simp [hfx]
      have hy_le :
          (y x : EReal) ≤
            sSup (Set.range fun z : E ↦ (y z : EReal) - f z) + (r : EReal) :=
        (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r))).1 hxy
      exact EReal.sub_le_of_le_add' hy_le
  | top =>
      simp

/-- The sum of a proper extended-real-valued function at a point and its Fenchel conjugate at
an algebraic dual vector is at least the dual pairing. -/
public theorem fenchel_inequality (f : E → EReal) (x : E) (y : Module.Dual ℝ E)
    (hproper : IsProperExtendedRealFunction f) :
    f x + conjugate_function f y ≥ (y x : EReal) := by
  have hx :
      (y x : EReal) - f x ≤ conjugate_function f y := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self x)
  rcases hproper.effective_domain_nonempty with ⟨z, hz⟩
  lift f z to ℝ using ⟨hz.ne, hproper.ne_bot z⟩ with fz hfz
  have hconj_ne_bot : conjugate_function f y ≠ ⊥ := by
    have hz' :
        ((y z : EReal) - f z) ≤ conjugate_function f y := by
      rw [conjugate_function_apply]
      exact le_sSup (Set.mem_range_self z)
    have hterm_ne_bot : ((y z : EReal) - f z) ≠ ⊥ := by
      rw [← hfz]
      simpa [EReal.coe_sub] using EReal.coe_ne_bot (y z - fz)
    exact bot_lt_iff_ne_bot.mp <| (bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hz'
  have hyx :
      (y x : EReal) ≤ conjugate_function f y + f x :=
    (EReal.sub_le_iff_le_add (.inl (hproper.ne_bot x)) (.inr hconj_ne_bot)).mp hx
  simpa [add_comm] using hyx

/-- Scaling an extended-real-valued function by a strictly positive real scalar scales its
Fenchel conjugate by the same scalar and rescales the dual argument by the reciprocal. -/
theorem conjugate_function_pos_real_mul
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f x) =
      fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y) := by
  funext y
  rw [conjugate_function_apply, conjugate_function_apply]
  -- Rewrite each Fenchel integrand into a positive scalar times the original conjugate integrand.
  have hIntegrand :
      (fun x : E ↦ (y x : EReal) - (α : EReal) * f x) =
        fun x : E ↦ (α : EReal) * (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
    funext x
    calc
      (y x : EReal) - (α : EReal) * f x
          = (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) - (α : EReal) * f x := by
              apply congrArg (fun z : EReal ↦ z - (α : EReal) * f x)
              symm
              rw [← EReal.coe_mul]
              congr 1
              simp [LinearMap.smul_apply, smul_eq_mul, one_div, hα.ne']
      _ = (α : EReal) * (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
            exact (EReal.mul_sub_of_nonneg_of_ne_top
              (by exact_mod_cast hα.le) (EReal.coe_ne_top α)).symm
  -- Pull the positive scalar through the supremum using the reusable order-isomorphism lemma.
  rw [hIntegrand, erealPosMul_sSup_range α hα]

end Dual

@[expose] public section Primal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal realization of the Fenchel conjugate evaluates the algebraic-dual conjugate
at the pairing functional `toDualMap ℝ E x` induced by each point `x` of the real inner-product
space. -/
public noncomputable abbrev conjugate_function_primal (f : E → EReal) : E → EReal :=
  fun x ↦ conjugate_function f (toDualMap ℝ E x)

/-- Evaluating the primal realization of the Fenchel conjugate at `x` is the conjugate of `f`
at the dual vector corresponding to `x`. -/
public theorem conjugate_function_primal_apply (f : E → EReal) (x : E) :
    conjugate_function_primal f x = conjugate_function f (toDualMap ℝ E x) :=
  rfl

open scoped Pointwise in
/-- On a real inner product space, scaling a function by a strictly positive real scalar
scales its primal Fenchel conjugate and rescales the conjugate argument by the reciprocal. -/
theorem conjugate_function_primal_pos_real_mul
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function_primal ((α : EReal) • f) =
      fun y ↦ (α : EReal) * conjugate_function_primal f ((1 / α) • y) := by
  funext y
  simpa [conjugate_function_primal_apply, Pi.smul_apply, smul_eq_mul] using!
    congrFun (conjugate_function_pos_real_mul f α hα) (toDualMap ℝ E y)

/-- On the real line, the Fenchel conjugate of an extended-real-valued function is the
supremum of the affine summands formed by ordinary real multiplication. -/
public theorem conjugate_function_primal_real_apply (f : ℝ → EReal) (x : ℝ) :
    conjugate_function_primal f x = sSup (Set.range fun t : ℝ ↦ ((t * x : ℝ) : EReal) - f t) := by
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  rfl

/-- The inner-product Fenchel conjugate of an extended-real-valued function agrees with
its algebraic-dual conjugate evaluated along the functionals induced by the inner product. -/
public theorem ERealFunction.conjugate_eq_conjugate_function_primal (f : E → EReal) :
    ERealFunction.conjugate f = conjugate_function_primal f := by
  funext u
  rw [ERealFunction.conjugate_apply, conjugate_function_primal_apply,
    conjugate_function_apply, sSup_range]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDualMap_apply_apply,
    real_inner_comm u]

namespace ERealFunction

open scoped InnerProductSpace

/-- The Fenchel conjugate of a proper extended-real-valued function on a real inner-product
space never takes the value `-∞`. -/
public theorem conjugate_ne_bot_of_isProper
    {f : E → EReal} (hproper : IsProperExtendedRealFunction f) (u : E) :
    f∗ u ≠ ⊥ := by
  rw [conjugate_eq_conjugate_function_primal, conjugate_function_primal_apply]
  exact conjugate_function_ne_bot_of_proper f hproper (toDualMap ℝ E u)

/-- For a proper extended-real-valued function on a real inner-product space, the Fenchel–Young
inequality bounds the inner product `⟪x, u⟫` above by `f x + f∗ u`. -/
public theorem fenchel_young_inequality
    {f : E → EReal} (hproper : IsProperExtendedRealFunction f) (x u : E) :
    ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ f x + f∗ u := by
  rw [conjugate_eq_conjugate_function_primal, conjugate_function_primal_apply]
  simpa only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDualMap_apply_apply,
    real_inner_comm x u] using fenchel_inequality f x (toDualMap ℝ E u) hproper

end ERealFunction

end Primal

@[expose] public section Separable

open scoped BigOperators

variable {p : ℕ} {E : Fin p → Type u}
variable [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- The affine perturbation of a proper separable sum on `Fin (n + 1)` splits into
its head coordinate term and the affine perturbation of its tail sum. -/
lemma fin_succ_affine_term_eq_head_add_tail
    {n : ℕ} {E : Fin (n + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) (x : ∀ i, E i) :
    (((LinearMap.lsum ℝ E ℝ y) x : ℝ) : EReal) - ∑ i, f i (x i) =
      ((y 0 (x 0) : EReal) - f 0 (x 0)) +
        ((((LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ))
            (fun i ↦ x i.succ) : ℝ) : EReal) -
          ∑ i : Fin n, f i.succ (x i.succ)) := by
  -- The tail sum inherits the no-`⊥` property from properness, so `EReal.neg_add` is safe.
  have htail_ne_bot : (∑ i : Fin n, f i.succ (x i.succ)) ≠ ⊥ := by
    intro hsum
    rcases WithBot.sum_eq_bot_iff.mp hsum with ⟨i, hi, hbot⟩
    exact (h_proper i.succ).ne_bot (x i.succ) hbot
  have hlin :
      (((LinearMap.lsum ℝ E ℝ y) x : ℝ) : EReal) =
        (y 0 (x 0) : EReal) +
          (((LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ))
              (fun i ↦ x i.succ) : ℝ) : EReal) := by
    -- `LinearMap.lsum` evaluates to the head dual pairing plus the tail pairing sum.
    simp [LinearMap.lsum_apply, Fin.sum_univ_succ, EReal.coe_add]
  have hsum :
      (∑ i, f i (x i)) = f 0 (x 0) + ∑ i : Fin n, f i.succ (x i.succ) := by
    simpa using (Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ f i (x i)))
  -- Rewrite both the linear pairing and the separable sum into head-plus-tail normal form.
  rw [hlin, hsum, sub_eq_add_neg]
  rw [EReal.neg_add (.inl ((h_proper 0).ne_bot (x 0))) (.inr htail_ne_bot)]
  -- After the normalization, the result is just reassociation of addition.
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The conjugate of a proper separable sum on `Fin (n + 1)` is the head conjugate
plus the conjugate of the tail separable sum at the corresponding algebraic dual vectors. -/
lemma conjugate_function_separable_sum_finSucc
    {n : ℕ} {E : Fin (n + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) :
    conjugate_function (fun x : ∀ i, E i ↦ ∑ i, f i (x i)) (LinearMap.lsum ℝ E ℝ y) =
      conjugate_function (f 0) (y 0) +
        conjugate_function
          (fun x : ∀ i : Fin n, E i.succ ↦ ∑ i, f i.succ (x i))
          (LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ)) := by
  let fullObj : (∀ i, E i) → EReal :=
    fun x ↦ (((LinearMap.lsum ℝ E ℝ y) x : ℝ) : EReal) - ∑ i, f i (x i)
  let headObj : E 0 → EReal := fun x0 ↦ (y 0 x0 : EReal) - f 0 x0
  let tailObj : (∀ i : Fin n, E i.succ) → EReal :=
    fun x ↦
      (((LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ)) x : ℝ) : EReal) -
        ∑ i, f i.succ (x i)
  let splitObj : E 0 × (∀ i : Fin n, E i.succ) → EReal :=
    fun p ↦ headObj p.1 + tailObj p.2
  -- Transport the full attainable-value range to the image of head and tail attainable values
  -- under addition.
  have hrange :
      Set.range fullObj = Set.image2 (· + ·) (Set.range headObj) (Set.range tailObj) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨headObj (x 0), ⟨x 0, rfl⟩, tailObj (fun i ↦ x i.succ), ⟨fun i ↦ x i.succ, rfl⟩, ?_⟩
      -- The head/tail affine normalization identifies the full value with the sum of the two
      -- coordinatewise perturbations.
      simpa [fullObj, headObj, tailObj] using
        (fin_succ_affine_term_eq_head_add_tail f h_proper y x).symm
    · rintro ⟨a, ⟨x0, rfl⟩, b, ⟨xtail, rfl⟩, rfl⟩
      refine ⟨Fin.cons x0 xtail, ?_⟩
      -- Reassemble a full vector from its head and tail coordinates and reuse the same
      -- normalization lemma in the opposite direction.
      simpa [fullObj, headObj, tailObj] using
        fin_succ_affine_term_eq_head_add_tail f h_proper y (Fin.cons x0 xtail)
  have hsplitRange :
      Set.image2 (· + ·) (Set.range headObj) (Set.range tailObj) = Set.range splitObj := by
    ext z
    constructor
    · rintro ⟨a, ⟨x0, rfl⟩, b, ⟨xtail, rfl⟩, rfl⟩
      exact ⟨(x0, xtail), rfl⟩
    · rintro ⟨⟨x0, xtail⟩, rfl⟩
      exact ⟨headObj x0, ⟨x0, rfl⟩, tailObj xtail, ⟨xtail, rfl⟩, rfl⟩
  -- Once the range is separated, the only remaining step is the `EReal` supremum identity over
  -- the product index.
  rw [conjugate_function_apply, conjugate_function_apply, conjugate_function_apply]
  rw [hrange, hsplitRange, sSup_range, sSup_range, sSup_range]
  simpa [splitObj, headObj, tailObj, iSup_prod'] using
    (EReal.iSup_add_eq_iSup_prod headObj tailObj).symm

/-- The conjugate of a finite separable sum of proper functions on a dependent product
of real modules is the sum of the coordinate conjugates at their algebraic dual vectors. -/
theorem conjugate_function_separable_sum_eq_sum_conjugate_function
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) :
    conjugate_function (fun x : ∀ i, E i ↦ ∑ i, f i (x i)) (LinearMap.lsum ℝ E ℝ y) =
      ∑ i, conjugate_function (f i) (y i) := by
  -- Induct on the number of coordinates using the head/tail split.
  revert y h_proper f
  induction p with
  | zero =>
      intro f h_proper y
      -- In the empty product, the objective and the conjugate sum are both the empty sum `0`.
      simp [conjugate_function_apply]
  | succ n ih =>
      intro f h_proper y
      -- Separate the first block from the tail and then apply the inductive hypothesis to the
      -- tail family.
      rw [conjugate_function_separable_sum_finSucc f h_proper y, Fin.sum_univ_succ]
      rw [ih (E := fun i : Fin n ↦ E i.succ)
        (fun i : Fin n ↦ f i.succ)
        (fun i : Fin n ↦ h_proper i.succ)
        (fun i : Fin n ↦ y i.succ)]

end Separable
