/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Prod
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Ext
public import ReasLib.CategoryTheory.Abelian.Projective.Ext.Linear

/-!
# The nodal ideal-power Ext counterexample

This file owns the explicit periodic ambient resolution, the finite-stage resolution windows,
and the resulting degree-two Ext models for `k[[x, y]] / (x * y)`.

@stack 0EH2
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open IadicFiniteModuleSystem.Ext
open MvPowerSeries

noncomputable section

universe u

namespace IadicFiniteModuleSystem.Ext.Nodal

/-- The two-variable formal power series ring `k[[x, y]]`. -/
@[stacks 0EH2 "two-variable formal power series ring in the nodal example"]
abbrev PowerSeriesRing (k : Type u) [Field k] : Type u :=
  MvPowerSeries (Fin 2) k

/-- The nodal relation `x * y` inside `k[[x, y]]`. -/
@[stacks 0EH2 "nodal relation"]
abbrev relation (k : Type u) [Field k] : PowerSeriesRing k :=
  X (0 : Fin 2) * X (1 : Fin 2)

/-- The nodal complete local ring `k[[x, y]] / (x * y)`. -/
@[stacks 0EH2 "nodal complete local ring"]
abbrev Ring (k : Type u) [Field k] : Type u :=
  PowerSeriesRing k ⧸ Ideal.span ({relation k} : Set (PowerSeriesRing k))

/-- The image of `x` in the nodal ring. -/
@[stacks 0EH2 "first nodal coordinate"]
abbrev x (k : Type u) [Field k] : Ring k :=
  Ideal.Quotient.mk _ (X (0 : Fin 2))

/-- The image of `y` in the nodal ring. -/
@[stacks 0EH2 "second nodal coordinate"]
abbrev y (k : Type u) [Field k] : Ring k :=
  Ideal.Quotient.mk _ (X (1 : Fin 2))

/-- The ideal `(x)` in the nodal ring. -/
@[stacks 0EH2 "distinguished ideal in the nodal counterexample"]
abbrev idealX (k : Type u) [Field k] : Ideal (Ring k) :=
  Ideal.span ({x k} : Set (Ring k))

/-- The ideal `(y)` in the nodal ring. -/
@[stacks 0EH2 "second coordinate ideal in the nodal example"]
abbrev idealY (k : Type u) [Field k] : Ideal (Ring k) :=
  Ideal.span ({y k} : Set (Ring k))

/-- The source module `M = A / (y)`; the final counterexample specializes the target to `N = M`. -/
@[stacks 0EH2 "module in the nodal Ext counterexample"]
abbrev quotientModule (k : Type u) [Field k] : ModuleCat (Ring k) :=
  ModuleCat.of (Ring k) ((Ring k) ⧸ idealY k)

/-- The nodal coordinates satisfy the defining relation `x * y = 0`. -/
@[simp, stacks 0EH2 "defining relation in the nodal ring"]
theorem x_mul_y (k : Type u) [Field k] : x k * y k = 0 := by
  rw [x, y, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (relation k))

/-- The nodal coordinates also satisfy the reversed defining relation `y * x = 0`. -/
@[simp, stacks 0EH2 "reversed defining relation in the nodal ring"]
theorem y_mul_x (k : Type u) [Field k] : y k * x k = 0 := by
  simpa only [mul_comm] using x_mul_y k

private theorem powerSeriesX_ne_zero (k : Type u) [Field k] (i : Fin 2) :
    (X i : PowerSeriesRing k) ≠ 0 := by
  intro h
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simpa using hcoeff

private theorem quotient_mul_factor (k : Type u) [Field k]
    (a b : PowerSeriesRing k) (ha : a ≠ 0) (hab : relation k = a * b)
    (z : Ring k) (hz : Ideal.Quotient.mk _ a * z = 0) :
    ∃ w : Ring k, Ideal.Quotient.mk _ b * w = z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : a * f ∈ Ideal.span ({relation k} : Set (PowerSeriesRing k)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using hz)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hf : f = b * g := mul_left_cancel₀ ha (by simpa only [hab, mul_assoc] using hg)
  refine ⟨Ideal.Quotient.mk _ g, ?_⟩
  rw [← map_mul, ← hf]

private theorem ambientMulXKernel (k : Type u) [Field k]
    (z : Ring k) (hz : x k * z = 0) : ∃ w : Ring k, y k * w = z :=
  quotient_mul_factor k _ _ (powerSeriesX_ne_zero k 0) rfl z hz

private theorem ambientMulYKernel (k : Type u) [Field k]
    (z : Ring k) (hz : y k * z = 0) : ∃ w : Ring k, x k * w = z :=
  quotient_mul_factor k _ _ (powerSeriesX_ne_zero k 1) (mul_comm _ _) z hz

/-- The regular module used in every term of the ambient periodic resolution. -/
@[stacks 0EH2 "regular module in the ambient periodic resolution"]
abbrev regularModule (k : Type u) [Field k] : ModuleCat (Ring k) :=
  ModuleCat.of (Ring k) (Ring k)

/-- Multiplication by `x` on the regular nodal-ring module. -/
@[stacks 0EH2 "multiplication by x in the ambient periodic resolution"]
abbrev mulX (k : Type u) [Field k] : regularModule k ⟶ regularModule k :=
  ModuleCat.ofHom (LinearMap.mulLeft (Ring k) (x k))

/-- Multiplication by `y` on the regular nodal-ring module. -/
@[stacks 0EH2 "multiplication by y in the ambient periodic resolution"]
abbrev mulY (k : Type u) [Field k] : regularModule k ⟶ regularModule k :=
  ModuleCat.ofHom (LinearMap.mulLeft (Ring k) (y k))

/-- Consecutive `x`-then-`y` differentials in the periodic resolution compose to zero. -/
theorem mulX_comp_mulY (k : Type u) [Field k] : mulX k ≫ mulY k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change y k * (x k * z) = 0
  rw [← mul_assoc, y_mul_x, zero_mul]

/-- Consecutive `y`-then-`x` differentials in the periodic resolution compose to zero. -/
theorem mulY_comp_mulX (k : Type u) [Field k] : mulY k ≫ mulX k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change x k * (y k * z) = 0
  rw [← mul_assoc, x_mul_y, zero_mul]

/-- Related degrees in the downward natural-number complex have opposite parity. -/
theorem ambientResolutionParity (i j : ℕ) (h : (ComplexShape.down ℕ).Rel i j) :
    Odd (i + j) :=
  _root_.ComplexShape.down_nat_odd_add h

/-- The explicit periodic chain complex
`⋯ ⟶ A ⟶[y] A ⟶[x] A ⟶[y] A` resolving `A / (y)`. -/
@[stacks 0EH2 "ambient periodic resolution complex"]
noncomputable def ambientResolutionComplex (k : Type u) [Field k] :
    ChainComplex (ModuleCat (Ring k)) ℕ :=
  HomologicalComplex.alternatingConst (regularModule k)
    (mulX_comp_mulY k) (mulY_comp_mulX k)
    ambientResolutionParity

private theorem ambientResolution_d_one_zero (k : Type u) [Field k] :
    (ambientResolutionComplex k).d 1 0 = mulY k := by
  have h1 : ¬ Even (1 : ℕ) := by
    rintro ⟨n, hn⟩
    omega
  unfold ambientResolutionComplex
  simp [HomologicalComplex.alternatingConst_d, ComplexShape.down_Rel, h1] <;> rfl

private theorem ambientYX_exact (k : Type u) [Field k] :
    (ShortComplex.mk (mulY k) (mulX k) (mulY_comp_mulX k)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  exact ambientMulXKernel k z hz

private theorem ambientXY_exact (k : Type u) [Field k] :
    (ShortComplex.mk (mulX k) (mulY k) (mulX_comp_mulY k)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  exact ambientMulYKernel k z hz

private theorem ambientExactAtSucc (k : Type u) [Field k] (n : ℕ) :
    (ambientResolutionComplex k).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  by_cases hn : Even (n + 1)
  · exact (ShortComplex.exact_iff_of_iso
      (HomologicalComplex.alternatingConstScIsoEven (regularModule k)
        (mulX_comp_mulY k) (mulY_comp_mulX k) ambientResolutionParity
        (i := n + 2) (j := n + 1) (k := n) rfl rfl hn)).mpr (ambientYX_exact k)
  · exact (ShortComplex.exact_iff_of_iso
      (HomologicalComplex.alternatingConstScIsoOdd (regularModule k)
        (mulX_comp_mulY k) (mulY_comp_mulX k) ambientResolutionParity
        (i := n + 2) (j := n + 1) (k := n) rfl rfl (Nat.not_even_iff_odd.mp hn))).mpr
      (ambientXY_exact k)

/-- The quotient map at degree zero of the ambient periodic resolution. -/
@[stacks 0EH2 "ambient periodic resolution augmentation map"]
abbrev ambientQuotient (k : Type u) [Field k] : regularModule k ⟶ quotientModule k :=
  ModuleCat.ofHom (Submodule.mkQ (idealY k : Submodule (Ring k) (Ring k)))

/-- The differential entering degree zero is killed by the quotient augmentation. -/
theorem ambientAugmentationCondition (k : Type u) [Field k] :
    (ambientResolutionComplex k).d 1 0 ≫ ambientQuotient k = 0 := by
  rw [ambientResolution_d_one_zero]
  apply ModuleCat.hom_ext
  change (ambientQuotient k).hom.comp (mulY k).hom = 0
  apply LinearMap.ext
  intro z
  change Ideal.Quotient.mk (idealY k) (y k * z) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)

/-- The explicit augmentation of the ambient periodic complex to `A / (y)`. -/
@[stacks 0EH2 "ambient periodic resolution augmentation"]
noncomputable def ambientAugmentation (k : Type u) [Field k] :
    ambientResolutionComplex k ⟶
      (ChainComplex.single₀ (ModuleCat (Ring k))).obj (quotientModule k) :=
  (ChainComplex.toSingle₀Equiv (ambientResolutionComplex k) (quotientModule k)).symm
    ⟨ambientQuotient k, ambientAugmentationCondition k⟩

/-- The ambient periodic augmentation is a free resolution of `A / (y)`. -/
@[stacks 0EH2 "ambient periodic free resolution"]
theorem ambientIsFreeResolution (k : Type u) [Field k] :
    ChainComplex.IsFreeResolution (ambientAugmentation k) := by
  have hq : QuasiIso (ambientAugmentation k) := by
    constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff]
      rw [ShortComplex.quasiIso_iff_of_zeros' _ (by simp)
        (by simp; rfl) (by simp; rfl)]
      have hf0 : (ambientAugmentation k).f 0 = ambientQuotient k := by
        unfold ambientAugmentation
        exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero
          (C := ambientResolutionComplex k) (X := quotientModule k)
          (ambientQuotient k) (ambientAugmentationCondition k)
      constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        change Ring k at z
        have hzq : Ideal.Quotient.mk (idealY k) z = 0 := by
          change ((ambientAugmentation k).f 0).hom z = 0 at hz
          rw [hf0] at hz
          exact hz
        have hzmem : z ∈ idealY k := Ideal.Quotient.eq_zero_iff_mem.mp hzq
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hzmem
        refine ⟨c, ?_⟩
        change ((ambientResolutionComplex k).d 1 0).hom c = z
        rw [ambientResolution_d_one_zero]
        change y k * c = z
        simpa only [mul_comm] using hc
      · change Epi ((ambientAugmentation k).f 0)
        rw [hf0]
        exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _
        (ChainComplex.exactAt_succ_single_obj (quotientModule k) n)]
      exact ambientExactAtSucc k n
  exact { toQuasiIso := hq, termwise_free := fun n => inferInstanceAs
    (Module.Free (Ring k) (Ring k)) }

/-- The mathlib projective-resolution owner associated to the explicit ambient periodic
resolution. -/
@[stacks 0EH2 "ambient periodic projective resolution"]
noncomputable def ambientProjectiveResolution (k : Type u) [Field k] :
    ProjectiveResolution (quotientModule k) :=
  { complex := ambientResolutionComplex k
    projective n := by
      change Projective (regularModule k)
      infer_instance
    π := ambientAugmentation k
    quasiIso := (ambientIsFreeResolution k).toQuasiIso }

/-- Evaluation at `1` followed by the scalar-span map recovers a morphism from the regular
module. -/
theorem regularHom_evalOne_left_inv
    (k : Type u) [Field k] (N : ModuleCat (Ring k))
    (f : regularModule k ⟶ N) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton (Ring k) N (f.hom 1)) = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change r • f.hom 1 = f.hom r
  simpa only [smul_eq_mul, mul_one] using (f.hom.map_smul r (1 : Ring k)).symm

/-- The scalar-span map evaluates at `1` to its defining vector. -/
theorem regularHom_evalOne_right_inv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (z : N) :
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (Ring k) N z)).hom 1 = z := by
  exact LinearMap.toSpanSingleton_apply_one (Ring k) N z

/-- Evaluation at `1` is additive on morphisms from the regular module. -/
theorem regularHom_evalOne_map_add
    (k : Type u) [Field k] (N : ModuleCat (Ring k))
    (f g : regularModule k ⟶ N) :
    (f + g).hom 1 = f.hom 1 + g.hom 1 := rfl

/-- Evaluation at `1` respects scalar multiplication on morphisms from the regular module. -/
theorem regularHom_evalOne_map_smul
    (k : Type u) [Field k] (N : ModuleCat (Ring k))
    (r : Ring k) (f : regularModule k ⟶ N) :
    (r • f).hom 1 = r • f.hom 1 := rfl

/-- The canonical linear equivalence `Hom_A(A, N) ≃ N`, given by evaluation at `1`. -/
@[stacks 0EH2 "evaluation equivalence for the ambient regular module"]
noncomputable def regularHomEquiv
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    (regularModule k ⟶ N) ≃ₗ[Ring k] N where
  toFun f := f.hom 1
  invFun z := ModuleCat.ofHom (LinearMap.toSpanSingleton (Ring k) N z)
  left_inv := regularHom_evalOne_left_inv k N
  right_inv := regularHom_evalOne_right_inv k N
  map_add' := regularHom_evalOne_map_add k N
  map_smul' := regularHom_evalOne_map_smul k N

/-- The degree identity selecting the unique component of a cochain into a complex concentrated
in degree zero. -/
theorem ambientCochainDegree_add (m : ℕ) :
    -(m : ℤ) + (m : ℤ) = 0 := neg_add_cancel _

/-- Every term of the chosen ambient projective resolution is the regular module. -/
theorem ambientProjectiveTerm_eq_regular
    (k : Type u) [Field k] (m : ℕ) :
    (ambientProjectiveResolution k).complex.X m = regularModule k := rfl

/-- The canonical identification of an ambient projective-resolution term with the regular
module. -/
@[stacks 0EH2 "regular terms of the ambient periodic projective resolution"]
noncomputable def ambientProjectiveTermIso
    (k : Type u) [Field k] (m : ℕ) :
    (ambientProjectiveResolution k).complex.X m ≅ regularModule k :=
  eqToIso (ambientProjectiveTerm_eq_regular k m)

/-- The numerator `N[y]` in the ambient `Ext²` computation, for an arbitrary target module
`N`. -/
@[stacks 0EH2 "y-torsion numerator in the ambient second Ext computation"]
abbrev yTorsion (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    Submodule (Ring k) N :=
  Submodule.torsionBy (Ring k) N (y k)

/-- The submodule `xN` in the ambient `Ext²` computation. -/
@[stacks 0EH2 "x-multiples in the ambient second Ext computation"]
abbrev xMultiples (k : Type u) [Field k] (N : ModuleCat (Ring k)) :
    Submodule (Ring k) N :=
  idealX k • (⊤ : Submodule (Ring k) N)

/-- The positive quotient ring at level `n` in the nodal example. -/
@[stacks 0EH2 "positive quotient ring in the nodal example"]
abbrev StageRing (k : Type u) [Field k] (n : ℕ+) : Type u :=
  IadicFiniteModuleSystem.stageRing (Ring k) (idealX k) n

/-- The reduction `Nₙ = N / I ^ n N` of an arbitrary nodal-ring module. -/
@[stacks 0EH2 "reduced module in the nodal example"]
abbrev stageModule (k : Type u) [Field k] (N : ModuleCat (Ring k)) (n : ℕ+) :
    ModuleCat (StageRing k n) :=
  Ideal.PowerQuotient.stageOver (idealX k) N (n : ℕ)

/-- The image of `x` in the positive quotient ring at level `n`. -/
@[stacks 0EH2 "first coordinate at a reduced stage"]
abbrev stageX (k : Type u) [Field k] (n : ℕ+) : StageRing k n :=
  Ideal.Quotient.mk ((idealX k) ^ (n : ℕ)) (x k)

/-- The image of `y` in the positive quotient ring at level `n`. -/
@[stacks 0EH2 "second coordinate at a reduced stage"]
abbrev stageY (k : Type u) [Field k] (n : ℕ+) : StageRing k n :=
  Ideal.Quotient.mk ((idealX k) ^ (n : ℕ)) (y k)

/-- The principal ideal generated by the image of `x` at level `n`. -/
@[stacks 0EH2 "first coordinate ideal at a reduced stage"]
abbrev stageIdealX (k : Type u) [Field k] (n : ℕ+) : Ideal (StageRing k n) :=
  Ideal.span ({stageX k n} : Set (StageRing k n))

/-- The regular module over the `n`th quotient ring. -/
@[stacks 0EH2 "regular module at a reduced stage"]
abbrev stageRegular (k : Type u) [Field k] (n : ℕ+) : ModuleCat (StageRing k n) :=
  ModuleCat.of (StageRing k n) (StageRing k n)

/-- Multiplication by `x` on the regular module at level `n`. -/
@[stacks 0EH2 "multiplication by x at a reduced stage"]
abbrev stageResolutionMulX (k : Type u) [Field k] (n : ℕ+) :
    stageRegular k n ⟶ stageRegular k n :=
  ModuleCat.ofHom (LinearMap.mulLeft (StageRing k n) (stageX k n))

/-- Multiplication by `y` on the regular module at level `n`. -/
@[stacks 0EH2 "multiplication by y at a reduced stage"]
abbrev stageResolutionMulY (k : Type u) [Field k] (n : ℕ+) :
    stageRegular k n ⟶ stageRegular k n :=
  ModuleCat.ofHom (LinearMap.mulLeft (StageRing k n) (stageY k n))

/-- The row map `(y, x ^ (n - 1)) : Aₙ² ⟶ Aₙ` in the reduced free resolution. -/
@[stacks 0EH2 "degree-three differential in the reduced free resolution"]
abbrev stageResolutionRow (k : Type u) [Field k] (n : ℕ+) :
    ModuleCat.of (StageRing k n) (StageRing k n × StageRing k n) ⟶ stageRegular k n :=
  ModuleCat.ofHom (LinearMap.coprod
    (LinearMap.mulLeft (StageRing k n) (stageY k n))
    (LinearMap.mulLeft (StageRing k n) (stageX k n ^ n.natPred)))

/-- Multiplication by `x` on the reduced target `Nₙ`. -/
@[stacks 0EH2 "multiplication by x on a reduced target"]
abbrev stageMulXMap
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (n : ℕ+) :
    stageModule k N n →ₗ[StageRing k n] stageModule k N n :=
  DistribSMul.toLinearMap (StageRing k n) (stageModule k N n) (stageX k n)

/-- The pair of actions `(y, x ^ (n - 1))` on the reduced target `Nₙ`. -/
@[stacks 0EH2 "relation map on a reduced target"]
abbrev stageRelationMap
    (k : Type u) [Field k] (N : ModuleCat (Ring k)) (n : ℕ+) :
    stageModule k N n →ₗ[StageRing k n] stageModule k N n × stageModule k N n :=
  LinearMap.prod
    (DistribSMul.toLinearMap (StageRing k n) (stageModule k N n) (stageY k n))
    (DistribSMul.toLinearMap (StageRing k n) (stageModule k N n)
      (stageX k n ^ n.natPred))

/-- The cycles of the reduced degree-two cochain window. -/
@[stacks 0EH2 "cycles in the reduced second Ext computation"]
abbrev stageNumerator (k : Type u) [Field k] (N : ModuleCat (Ring k)) (n : ℕ+) :
    Submodule (StageRing k n) (stageModule k N n) :=
  LinearMap.ker (stageRelationMap k N n)

/-- The submodule `xNₙ` in the reduced second Ext computation. -/
@[stacks 0EH2 "x-multiples in the reduced second Ext computation"]
abbrev stageXMultiples (k : Type u) [Field k] (N : ModuleCat (Ring k)) (n : ℕ+) :
    Submodule (StageRing k n) (stageModule k N n) :=
  stageIdealX k n • (⊤ : Submodule (StageRing k n) (stageModule k N n))

variable (k : Type u) [Field k]

end IadicFiniteModuleSystem.Ext.Nodal
