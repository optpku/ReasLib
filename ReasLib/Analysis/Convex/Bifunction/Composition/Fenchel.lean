/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AffineFunction.CoordinateDual
public import ReasLib.Analysis.Convex.Bifunction.Composition
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.IndicatorPairing
public import ReasLib.Analysis.Convex.LinearImage
public import ReasLib.Optimization.Duality.FenchelCoordinate
public import ReasLib.Optimization.Duality.FenchelCoordinate.Qualification
import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate
import ReasLib.Analysis.Convex.Function.LinearPreimage
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.Convex.ProperFunctionOn.Jensen
import ReasLib.Data.EReal.Infimum.Separable
import ReasLib.Data.EReal.RealTranslation
import Mathlib.Tactic.Ring

/-!
# Fenchel duality for convex bifunction composition

For bifunctions `F(u, x)` and `G(x, y)`, infimal composition eliminates the shared
variable `x` from `F(u, x) + G(x, y)`. Fixing input and output dual variables gives two
marginals on the middle space. `Bifunction.primalMiddle` takes an infimum over `u`
after adding the input pairing, and `Bifunction.dualMiddle` takes a supremum over `y`
of the output pairing minus `G(x, y)`. Joint proper convexity of the respective
factors gives convexity of the first marginal and concavity of the second.

At reversed input and output slopes, eliminating `u` and `y` gives the difference
of the two marginals on their common effective domain and `⊤` outside it. Shifting
the middle argument of `G` translates the argument of the second marginal. On the
dual side, the adjoints are expressed through convex and concave Fenchel conjugates,
and their supremal composition is the supremum of the Fenchel dual objective.
Intersecting relative interiors of the projected effective domains give the
Fenchel qualification for the two marginals.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Bifunction

/-- The three-variable composition objective is `h(u, x, y) = F u x + G x y`. -/
noncomputable def compositionObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (u : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin p → ℝ) : EReal :=
  F.toFun u x + G.toFun x y

/-- The composition objective packed in block order `x | (u | y)` on `ℝ^(n + (m + p))`,
so the middle variable can be eliminated along the first block projection. -/
noncomputable def packedCompositionObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p) :
    (Fin (n + (m + p)) → ℝ) → EReal :=
  fun w =>
    compositionObjective F G
      (projXLinearMap (n := m) (m := p)
        (projLamLinearMap (n := n) (m := m + p) w))
      (projXLinearMap (n := n) (m := m + p) w)
      (projLamLinearMap (n := m) (m := p)
        (projLamLinearMap (n := n) (m := m + p) w))

/-- The primal middle marginal `f(x) = inf_u {⟨u, u*⟩ + F u x}`, equivalently
`inf_u {⟨u, u*⟩ - (F_* x)(u)}` for the inverse bifunction `F_*`. -/
noncomputable def primalMiddle
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ)) : (Fin n → ℝ) → EReal :=
  fun x => bifunctionLeftPairing (fun x u => F.toFun u x) x uStar

/-- The dual middle marginal `g(x) = sup_y {⟨y, y*⟩ - G x y}`. -/
noncomputable def dualMiddle
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ)) : (Fin n → ℝ) → EReal :=
  fun x => ⨆ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + (-G.toFun x y)

/-- The primal middle marginal `x ↦ inf_u {⟨u, u*⟩ + F u x}` is convex when `F` is jointly
proper convex. -/
lemma convexOn_primalMiddle
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ))
    (hF_properConvex : ProperConvexBifunction F.toFun) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (primalMiddle F uStar) := by
  let packedGraphMap : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin (m + n) → ℝ) :=
    { toFun := fun z =>
        Fin.append
          (projLamLinearMap (n := n) (m := m) z)
          (projXLinearMap (n := n) (m := m) z)
      map_add' := by
        intro z₁ z₂
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_left, Pi.add_apply]
        | right i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_right, Pi.add_apply]
      map_smul' := by
        intro a z
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_left, Pi.smul_apply]
        | right i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_right, Pi.smul_apply] }
  let objective : (Fin (n + m) → ℝ) → EReal :=
    fun z =>
      ((uStar (projLamLinearMap (n := n) (m := m) z) : ℝ) : EReal) +
        bifunctionGraphFunction F.toFun (packedGraphMap z)
  have hProjLam_surj : Function.Surjective (projLamLinearMap (n := n) (m := m)) := by
    intro u
    refine ⟨Fin.append (0 : Fin n → ℝ) u, ?_⟩
    ext i
    simp [projLamLinearMap, Fin.append_right]
  have hPackedGraphMap_surj : Function.Surjective packedGraphMap := by
    intro z
    refine ⟨Fin.append
      (fun j : Fin n => z (Fin.natAdd m j))
      (fun i : Fin m => z (Fin.castAdd n i)), ?_⟩
    ext i
    cases i using Fin.addCases with
    | left i =>
        simp [packedGraphMap, projLamLinearMap, projXLinearMap, Fin.append_left]
    | right i =>
        simp [packedGraphMap, projLamLinearMap, projXLinearMap, Fin.append_right]
  have hLinearProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + m) → ℝ))
        (fun z : Fin (n + m) → ℝ =>
          ((uStar (projLamLinearMap (n := n) (m := m) z) : ℝ) : EReal)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := projLamLinearMap (n := n) (m := m)) hProjLam_surj
      (LinearMap.properConvexFunctionOn_coe uStar)
  have hGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (bifunctionGraphFunction F.toFun) := by
    exact
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction F.toFun) hF_properConvex.2
  have hPackedGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + m) → ℝ))
        (fun z : Fin (n + m) → ℝ => bifunctionGraphFunction F.toFun (packedGraphMap z)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := packedGraphMap) hPackedGraphMap_surj hGraphProper
  have hObjectiveConv :
      ConvexFunctionOn (Set.univ : Set (Fin (n + m) → ℝ)) objective := by
    simpa [objective] using
      (convexFunctionOn_add_of_proper
        (n := n + m) hLinearProper hPackedGraphProper)
  have hFiberConv :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x : Fin n → ℝ =>
          sInf {r : EReal |
            ∃ z : Fin (n + m) → ℝ,
              projXLinearMap (n := n) (m := m) z = x ∧ r = objective z}) := by
    simpa using
      (convexFunctionOn_inf_fiber_linearMap
        (A := projXLinearMap (n := n) (m := m))
        (h := objective) hObjectiveConv)
  have hEq :
      (fun x : Fin n → ℝ =>
        sInf {r : EReal |
          ∃ z : Fin (n + m) → ℝ,
            projXLinearMap (n := n) (m := m) z = x ∧ r = objective z}) =
        primalMiddle F uStar := by
    funext x
    have hset :
        {r : EReal |
            ∃ z : Fin (n + m) → ℝ,
              projXLinearMap (n := n) (m := m) z = x ∧ r = objective z} =
          Set.range (fun u : Fin m → ℝ => ((uStar u : ℝ) : EReal) + F.toFun u x) := by
      ext r
      constructor
      · rintro ⟨z, hz, rfl⟩
        subst x
        refine ⟨projLamLinearMap (n := n) (m := m) z, ?_⟩
        simp only [objective, bifunctionGraphFunction, packedGraphMap, LinearMap.coe_mk,
          AddHom.coe_mk, Fin.append_left, Fin.append_right]
      · rintro ⟨u, rfl⟩
        refine ⟨Fin.append x u, ?_, ?_⟩
        · ext i
          simp [projXLinearMap, Fin.append_left]
        · have hLam : projLamLinearMap (n := n) (m := m) (Fin.append x u) = u := by
            funext i
            exact Fin.append_right x u i
          have hX : projXLinearMap (n := n) (m := m) (Fin.append x u) = x := by
            funext i
            exact Fin.append_left x u i
          simp only [objective, packedGraphMap, bifunctionGraphFunction, LinearMap.coe_mk,
            AddHom.coe_mk, hLam, hX, Fin.append_left, Fin.append_right]
    rw [hset, sInf_range, primalMiddle, bifunctionLeftPairing]
  simpa [hEq] using hFiberConv

/-- The primal middle marginal at `x` is the infimum of the input pairing minus the inverse
bifunction `F_*` evaluated at `x` and the input. -/
lemma primalMiddle_eq_iInf_inverse
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ)) (x : Fin n → ℝ) :
    primalMiddle F uStar x =
      ⨅ u : Fin m → ℝ, ((uStar u : ℝ) : EReal) + (-bifunctionInverse F.toFun x u) := by
  simp [primalMiddle, bifunctionLeftPairing, bifunctionInverse]

/-- At the opposite input slope, the primal middle marginal is the infimum of `F u x` minus
the input pairing. -/
lemma primalMiddle_neg_dual_apply
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ)) (x : Fin n → ℝ) :
    primalMiddle F (-uStar) x =
      ⨅ u : Fin m → ℝ, (-((uStar u : ℝ) : EReal)) + F.toFun u x := by
  simp [primalMiddle, bifunctionLeftPairing]

/-- The dual middle marginal is the supremum of the output pairing minus the bifunction value. -/
lemma dualMiddle_apply
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ)) (x : Fin n → ℝ) :
    dualMiddle G yStar x =
      ⨆ y : Fin p → ℝ, (((yStar y : ℝ) : EReal) - G.toFun x y) := by
  simp [dualMiddle, sub_eq_add_neg]

/-- The negative of the dual middle marginal at the opposite output slope is the infimum
`inf_y {⟨y, y*⟩ + G x y}`. -/
lemma neg_dualMiddle_neg_dual_eq_iInf
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ)) (x : Fin n → ℝ) :
    -(dualMiddle G (-yStar) x) =
      ⨅ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + G.toFun x y := by
  have hNeg (y : Fin p → ℝ) :
      (((-yStar) y : ℝ) : EReal) + (-G.toFun x y) =
        -(((yStar y : ℝ) : EReal) + G.toFun x y) := by
    simpa only [LinearMap.neg_apply, EReal.coe_neg, sub_eq_add_neg] using
      (EReal.neg_add (x := ((yStar y : ℝ) : EReal)) (y := G.toFun x y)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).symm
  unfold dualMiddle
  simp_rw [hNeg]
  have hInf :
      (⨆ y : Fin p → ℝ, -(((yStar y : ℝ) : EReal) + G.toFun x y)) =
        -(⨅ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + G.toFun x y) :=
    (EReal.negOrderIso.map_iInf
      (fun y : Fin p → ℝ => ((yStar y : ℝ) : EReal) + G.toFun x y)).symm
  rw [hInf, neg_neg]

/-- The reduced objective at a fixed middle coordinate `x` is the nested infimum over
`u` and `y` of `⟨y, y*⟩ - ⟨u, u*⟩ + (F u x + G x y)`. -/
noncomputable def middleReducedObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) : (Fin n → ℝ) → EReal :=
  fun x =>
    ⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ,
      ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
        (F.toFun u x + G.toFun x y)

/-- The second-shift reduction takes the partial infimum over `u` and `y` with the second
factor evaluated at `x + z`. This is the reduction underlying the value function
`z ↦ inf_x (f x - g (x + z))` on the common shifted effective domain. -/
noncomputable def shiftedMiddleReducedObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) : (Fin n → ℝ) → (Fin n → ℝ) → EReal :=
  fun z x =>
    ⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ,
      ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
        (F.toFun u x + G.toFun (x + z) y)

/-- At any middle coordinate where both tilted slices have a value below `⊤`, the reduced
objective splits as `f(x) - g(x)` with the two marginal slopes reversed. -/
lemma middleReducedObjective_eq_marginalDifference
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) (x : Fin n → ℝ)
    (hPrimalFinite : ∃ u : Fin m → ℝ, (-((uStar u : ℝ) : EReal)) + F.toFun u x < ⊤)
    (hDualFinite : ∃ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + G.toFun x y < ⊤) :
    middleReducedObjective F G yStar uStar x =
      primalMiddle F (-uStar) x +
        -(dualMiddle G (-yStar) x) := by
  let A : (Fin m → ℝ) → EReal := fun u =>
    (-((uStar u : ℝ) : EReal)) + F.toFun u x
  let B : (Fin p → ℝ) → EReal := fun y =>
    ((yStar y : ℝ) : EReal) + G.toFun x y
  have hNested :
      middleReducedObjective F G yStar uStar x =
        (⨅ q : (Fin m → ℝ) × (Fin p → ℝ), A q.1 + B q.2) := by
    rw [middleReducedObjective]
    have hReassoc :
        (⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ,
            ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
              (F.toFun u x + G.toFun x y)) =
          (⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ, A u + B y) := by
      refine iInf_congr ?_
      intro u
      refine iInf_congr ?_
      intro y
      simp [A, B, add_assoc, add_left_comm, add_comm]
    rw [hReassoc]
    exact iInf_prod' (fun u y => A u + B y)
  rw [hNested]
  rw [EReal.iInf_prod_add_of_exists_lt_top A B hPrimalFinite hDualFinite]
  have hA :
      (⨅ u : Fin m → ℝ, A u) =
        primalMiddle F (-uStar) x := by
    symm
    exact primalMiddle_neg_dual_apply F uStar x
  have hB :
      (⨅ y : Fin p → ℝ, B y) =
        -(dualMiddle G (-yStar) x) := by
    symm
    exact neg_dualMiddle_neg_dual_eq_iInf G yStar x
  rw [hA, hB]

/-- The second-shift reduction splits as `f(x) - g(x + z)` when the first tilted slice at
`x` and the second at `x + z` each have a value below `⊤`. -/
lemma shiftedMiddleReducedObjective_eq_marginalDifference
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ))
    (z x : Fin n → ℝ)
    (hPrimalFinite : ∃ u : Fin m → ℝ, (-((uStar u : ℝ) : EReal)) + F.toFun u x < ⊤)
    (hDualFinite : ∃ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + G.toFun (x + z) y < ⊤) :
    shiftedMiddleReducedObjective F G yStar uStar z x =
      primalMiddle F (-uStar) x +
        -(dualMiddle G (-yStar) (x + z)) := by
  let A : (Fin m → ℝ) → EReal := fun u =>
    (-((uStar u : ℝ) : EReal)) + F.toFun u x
  let B : (Fin p → ℝ) → EReal := fun y =>
    ((yStar y : ℝ) : EReal) + G.toFun (x + z) y
  have hNested :
      shiftedMiddleReducedObjective F G yStar uStar z x =
        (⨅ q : (Fin m → ℝ) × (Fin p → ℝ), A q.1 + B q.2) := by
    rw [shiftedMiddleReducedObjective]
    have hReassoc :
        (⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ,
            ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
              (F.toFun u x + G.toFun (x + z) y)) =
          (⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ, A u + B y) := by
      refine iInf_congr ?_
      intro u
      refine iInf_congr ?_
      intro y
      simp [A, B, add_assoc, add_left_comm, add_comm]
    rw [hReassoc]
    exact iInf_prod' (fun u y => A u + B y)
  rw [hNested]
  rw [EReal.iInf_prod_add_of_exists_lt_top A B hPrimalFinite hDualFinite]
  have hA :
      (⨅ u : Fin m → ℝ, A u) =
        primalMiddle F (-uStar) x := by
    symm
    exact primalMiddle_neg_dual_apply F uStar x
  have hB :
      (⨅ y : Fin p → ℝ, B y) =
        -(dualMiddle G (-yStar) (x + z)) := by
    symm
    exact neg_dualMiddle_neg_dual_eq_iInf G yStar (x + z)
  rw [hA, hB]

/-- When `G` is jointly proper convex, the negative of the dual middle marginal at the
opposite output slope is convex in the middle variable. -/
lemma convexOn_neg_dualMiddle_neg_dual
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fun x : Fin n → ℝ => -(dualMiddle G (-yStar) x)) := by
  let objective : (Fin (n + p) → ℝ) → EReal :=
    fun z =>
      ((yStar (projLamLinearMap (n := n) (m := p) z) : ℝ) : EReal) +
        bifunctionGraphFunction G.toFun z
  have hProjLam_surj : Function.Surjective (projLamLinearMap (n := n) (m := p)) := by
    intro y
    refine ⟨Fin.append (0 : Fin n → ℝ) y, ?_⟩
    ext i
    simp [projLamLinearMap, Fin.append_right]
  have hLinearProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + p) → ℝ))
        (fun z : Fin (n + p) → ℝ =>
          ((yStar (projLamLinearMap (n := n) (m := p) z) : ℝ) : EReal)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := projLamLinearMap (n := n) (m := p)) hProjLam_surj
      (LinearMap.properConvexFunctionOn_coe yStar)
  have hGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + p) → ℝ))
        (bifunctionGraphFunction G.toFun) := by
    exact
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction G.toFun) hG_properConvex.2
  have hObjectiveConv :
      ConvexFunctionOn (Set.univ : Set (Fin (n + p) → ℝ)) objective := by
    simpa [objective] using
      (convexFunctionOn_add_of_proper
        (n := n + p) hLinearProper hGraphProper)
  have hFiberConv :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x : Fin n → ℝ =>
          sInf {r : EReal |
            ∃ z : Fin (n + p) → ℝ,
              projXLinearMap (n := n) (m := p) z = x ∧ r = objective z}) := by
    simpa using
      (convexFunctionOn_inf_fiber_linearMap
        (A := projXLinearMap (n := n) (m := p))
        (h := objective) hObjectiveConv)
  have hEq :
      (fun x : Fin n → ℝ =>
        sInf {r : EReal |
          ∃ z : Fin (n + p) → ℝ,
            projXLinearMap (n := n) (m := p) z = x ∧ r = objective z}) =
        (fun x : Fin n → ℝ => -(dualMiddle G (-yStar) x)) := by
    funext x
    have hset :
        {r : EReal |
            ∃ z : Fin (n + p) → ℝ,
              projXLinearMap (n := n) (m := p) z = x ∧ r = objective z} =
          Set.range (fun y : Fin p → ℝ => ((yStar y : ℝ) : EReal) + G.toFun x y) := by
      ext r
      constructor
      · rintro ⟨z, hz, rfl⟩
        subst x
        refine ⟨projLamLinearMap (n := n) (m := p) z, ?_⟩
        change
          ((yStar (projLamLinearMap (n := n) (m := p) z) : ℝ) : EReal) +
              G.toFun (fun i => z (Fin.castAdd p i)) (fun j => z (Fin.natAdd n j)) =
            objective z
        rfl
      · rintro ⟨y, rfl⟩
        refine ⟨Fin.append x y, ?_, ?_⟩
        · ext i
          simp [projXLinearMap, Fin.append_left]
        · have hLam : projLamLinearMap (n := n) (m := p) (Fin.append x y) = y := by
            funext i
            exact Fin.append_right x y i
          simp only [objective, bifunctionGraphFunction, hLam, Fin.append_left, Fin.append_right]
    rw [hset, sInf_range]
    simpa using
      (neg_dualMiddle_neg_dual_eq_iInf
        (G := G) (yStar := yStar) (x := x)).symm
  simpa [hEq] using hFiberConv

/-- The first adjoint factor is the negative Fenchel conjugate of the primal middle marginal
at the reversed input slope and the negated coordinate vector of the middle dual variable. -/
lemma adjoint_eq_neg_fenchelConjugate_primalMiddle
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (xStar : Module.Dual ℝ (Fin n → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionAdjoint F.toFun xStar uStar =
      -ERealConvex.fenchelConjugate
        (primalMiddle F (-uStar))
        (-((dotProductEquiv ℝ (Fin n)).symm xStar)) := by
  let xVec : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xStar
  have hSlice :
      bifunctionAdjoint F.toFun xStar uStar =
        ⨅ x : Fin n → ℝ,
          (((xVec ⬝ᵥ x : ℝ) : EReal) +
            primalMiddle F (-uStar) x) := by
    rw [bifunctionAdjoint, iInf_comm]
    refine iInf_congr ?_
    intro x
    have hpair : (xVec ⬝ᵥ x) = xStar x := by
      simpa [xVec] using
        (dotProductEquiv_apply_apply ℝ (Fin n) ((dotProductEquiv ℝ (Fin n)).symm xStar) x).symm
    have hRewrite :
        (⨅ u : Fin m → ℝ, ((xStar x : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + F.toFun u x) =
          (((xStar x : ℝ) : EReal) +
            ⨅ u : Fin m → ℝ, (-((uStar u : ℝ) : EReal)) + F.toFun u x) := by
      have hPointwise :
          (⨅ u : Fin m → ℝ, ((xStar x : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + F.toFun u x) =
            (⨅ u : Fin m → ℝ, ((xStar x : ℝ) : EReal) +
              ((-((uStar u : ℝ) : EReal)) + F.toFun u x)) := by
        refine iInf_congr ?_
        intro u
        simp [add_assoc, add_comm]
      rw [hPointwise]
      symm
      exact
        EReal.real_add_iInf (xStar x)
          (fun u : Fin m → ℝ => (-((uStar u : ℝ) : EReal)) + F.toFun u x)
    rw [hRewrite]
    have hpairE :
        ((xStar x : ℝ) : EReal) = (((xVec ⬝ᵥ x : ℝ) : EReal)) := by
      exact congrArg (fun r : ℝ => (r : EReal)) hpair.symm
    rw [hpairE]
    simp [primalMiddle, bifunctionLeftPairing]
  rw [ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg, hSlice]
  refine iInf_congr fun x => ?_
  simp [xVec, sub_eq_add_neg, dotProduct_neg, dotProduct_comm, add_comm]

/-- The second adjoint factor is the concave Fenchel conjugate of the dual middle marginal
at the reversed output slope and the negated coordinate vector of the middle dual variable. -/
lemma adjoint_eq_concaveConjugate_dualMiddle
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    bifunctionAdjoint G.toFun yStar xStar =
      ERealConvex.concaveConjugate
        (dualMiddle G (-yStar))
        (-((dotProductEquiv ℝ (Fin n)).symm xStar)) := by
  let xVec : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xStar
  calc
    bifunctionAdjoint G.toFun yStar xStar
        = ⨅ x : Fin n → ℝ,
            ((((-xVec) ⬝ᵥ x : ℝ) : EReal) -
              dualMiddle G (-yStar) x) := by
            rw [bifunctionAdjoint]
            refine iInf_congr ?_
            intro x
            have hpair : (xVec ⬝ᵥ x) = xStar x := by
              simpa [xVec] using
                (dotProductEquiv_apply_apply ℝ (Fin n)
                  ((dotProductEquiv ℝ (Fin n)).symm xStar) x).symm
            have hpairNeg :
                (((-xVec) ⬝ᵥ x : ℝ)) = -(xStar x) := by
              calc
                (((-xVec) ⬝ᵥ x : ℝ)) = -(xVec ⬝ᵥ x) := by
                    simp [dotProduct]
                _ = -(xStar x) := by rw [hpair]
            have hRewrite :
                (⨅ y : Fin p → ℝ,
                    ((yStar y : ℝ) : EReal) + (-((xStar x : ℝ) : EReal)) + G.toFun x y) =
                  ((-((xStar x : ℝ) : EReal)) +
                    ⨅ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + G.toFun x y) := by
              have hPointwise :
                  (⨅ y : Fin p → ℝ,
                      ((yStar y : ℝ) : EReal) + (-((xStar x : ℝ) : EReal)) + G.toFun x y) =
                    (⨅ y : Fin p → ℝ,
                      (-((xStar x : ℝ) : EReal)) +
                        (((yStar y : ℝ) : EReal) + G.toFun x y)) := by
                refine iInf_congr ?_
                intro y
                simp [add_left_comm, add_comm]
              rw [hPointwise]
              symm
              exact
                EReal.real_add_iInf (-(xStar x))
                  (fun y : Fin p → ℝ => ((yStar y : ℝ) : EReal) + G.toFun x y)
            rw [hRewrite, ← neg_dualMiddle_neg_dual_eq_iInf]
            have hpairNegE :
                (((-xVec) ⬝ᵥ x : ℝ) : EReal) = (-((xStar x : ℝ) : EReal)) := by
              simpa only [EReal.coe_neg] using congrArg (fun r : ℝ => (r : EReal)) hpairNeg
            rw [← hpairNegE]
            simp [sub_eq_add_neg]
    _ = ERealConvex.concaveConjugate
          (dualMiddle G (-yStar)) (-xVec) := by
          rw [ERealConvex.concaveConjugate_eq_neg_fenchelConjugate,
            ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg, neg_neg]
          refine iInf_congr ?_
          intro x
          simp [sub_eq_add_neg, dotProduct_comm, add_comm]

/-- The supremal composition of the adjoints is the supremum of the Fenchel dual objective
for the two marginals at reversed slopes, indexed by the algebraic middle dual. -/
lemma composeSup_adjoint_eq_iSup_fenchelDualObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionComposeSupGeneric (bifunctionAdjoint F.toFun) (bifunctionAdjoint G.toFun)
        yStar uStar =
      ⨆ xStar : Module.Dual ℝ (Fin n → ℝ),
        ERealConvex.fenchelDualObjective
          (primalMiddle F (-uStar))
          (dualMiddle G (-yStar))
          (-((dotProductEquiv ℝ (Fin n)).symm xStar)) := by
  rw [bifunctionComposeSupGeneric]
  refine iSup_congr ?_
  intro xStar
  rw [adjoint_eq_concaveConjugate_dualMiddle,
    adjoint_eq_neg_fenchelConjugate_primalMiddle]
  simp [ERealConvex.fenchelDualObjective, sub_eq_add_neg]

/-- The effective domain of the primal middle marginal is the domain of the inverse
bifunction `F_*`, consisting of the middle points where some `F u x` is below `⊤`. -/
lemma effectiveDomain_primalMiddle
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    effectiveDomain (Set.univ : Set (Fin n → ℝ))
        (primalMiddle F uStar) =
      bifunctionDomBot (bifunctionInverse F.toFun) := by
  ext x
  constructor
  · intro hx
    rw [effectiveDomain_eq] at hx
    by_contra hxDom
    have hAllTop : ∀ u : Fin m → ℝ, F.toFun u x = (⊤ : EReal) := by
      intro u
      by_contra hu
      apply hxDom
      refine ⟨u, ?_⟩
      simpa [bifunctionInverse] using hu
    have : primalMiddle F uStar x = (⊤ : EReal) := by
      simp [primalMiddle, bifunctionLeftPairing, hAllTop]
    exact (lt_irrefl (⊤ : EReal)) (this ▸ hx.2)
  · intro hx
    simp [bifunctionDomBot, bifunctionInverse] at hx
    rcases hx with ⟨u, hu⟩
    rw [effectiveDomain_eq]
    refine ⟨by simp, ?_⟩
    have hTerm_ne_top :
        ((uStar u : ℝ) : EReal) + F.toFun u x ≠ (⊤ : EReal) := by
      exact EReal.add_ne_top (EReal.coe_ne_top _) hu
    have hlt_top :
        ((uStar u : ℝ) : EReal) + F.toFun u x < (⊤ : EReal) :=
      lt_top_iff_ne_top.mpr hTerm_ne_top
    have hle :
        primalMiddle F uStar x ≤
          ((uStar u : ℝ) : EReal) + F.toFun u x := by
      rw [primalMiddle]
      exact iInf_le _ u
    exact lt_of_le_of_lt hle hlt_top

/-- The effective domain of the negated dual middle marginal is the domain of `G`,
consisting of the middle points where some `G x y` is below `⊤`. -/
lemma concaveEffectiveDomain_dualMiddle
    {n p : Nat} (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ)) :
    effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(dualMiddle G yStar z)) =
      bifunctionDom G.toFun := by
  ext x
  constructor
  · intro hx
    simp [effectiveDomain_eq] at hx
    by_contra hxDom
    have hAllTop : ∀ y : Fin p → ℝ, G.toFun x y = (⊤ : EReal) := by
      intro y
      by_contra hy
      apply hxDom
      exact ⟨y, hy⟩
    have : dualMiddle G yStar x = (⊥ : EReal) := by
      have hneg := neg_dualMiddle_neg_dual_eq_iInf
        (G := G) (yStar := -yStar) (x := x)
      have htopInf : (⨅ y : Fin p → ℝ, ((((-yStar) y : ℝ) : EReal) + G.toFun x y)) = (⊤ : EReal) := by
        simp [hAllTop]
      have htop : -(dualMiddle G yStar x) = (⊤ : EReal) := by
        simpa using hneg.trans htopInf
      simpa using congrArg Neg.neg htop
    have hnegTop : -(dualMiddle G yStar x) = (⊤ : EReal) := by
      simpa using congrArg Neg.neg this
    exact (lt_irrefl (⊤ : EReal)) (hnegTop ▸ hx)
  · intro hx
    simp [bifunctionDom] at hx
    rcases hx with ⟨y, hy⟩
    simp [effectiveDomain_eq]
    have hneg :
        -(dualMiddle G yStar x) =
          ⨅ y' : Fin p → ℝ, ((((-yStar) y' : ℝ) : EReal) + G.toFun x y') := by
      simpa using
        (neg_dualMiddle_neg_dual_eq_iInf
          (G := G) (yStar := -yStar) (x := x))
    rw [hneg]
    have hTerm_ne_top :
        ((((-yStar) y : ℝ) : EReal) + G.toFun x y) ≠ (⊤ : EReal) := by
      exact EReal.add_ne_top (EReal.coe_ne_top _) hy
    have hlt_top :
        ((((-yStar) y : ℝ) : EReal) + G.toFun x y) < (⊤ : EReal) :=
      lt_top_iff_ne_top.mpr hTerm_ne_top
    have hle :
        (⨅ y' : Fin p → ℝ, ((((-yStar) y' : ℝ) : EReal) + G.toFun x y')) ≤
          ((((-yStar) y : ℝ) : EReal) + G.toFun x y) := by
      exact iInf_le _ y
    exact lt_of_le_of_lt hle hlt_top

/-- If the intrinsic interiors of the inverse first-factor domain and second-factor domain
meet, the two middle marginals at reversed slopes satisfy the relative-interior qualification. -/
lemma fenchelQualification_of_intrinsicInterior
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ))
    (hri :
      (intrinsicInterior ℝ (bifunctionDomBot (bifunctionInverse F.toFun)) ∩
        intrinsicInterior ℝ (bifunctionDom G.toFun)).Nonempty) :
    ERealConvex.RelativeInteriorQualification
      (primalMiddle F (-uStar))
      (dualMiddle G (-yStar)) := by
  simpa only [ERealConvex.RelativeInteriorQualification, effectiveDomain_primalMiddle,
    concaveEffectiveDomain_dualMiddle, euclideanRelativeInterior_fin_eq_intrinsicInterior] using hri

/-- The middle reduction is the difference of the two marginals at reversed slopes on their
common convex and concave effective domain, and equals `⊤` off that domain. -/
lemma middleReducedObjective_eq_guardedPrimalDifference
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) (x : Fin n → ℝ) :
    middleReducedObjective F G yStar uStar x =
      ERealConvex.guardedPrimalDifference
        (primalMiddle F (-uStar))
        (dualMiddle G (-yStar)) x := by
  let f : (Fin n → ℝ) → EReal :=
    primalMiddle F (-uStar)
  let g : (Fin n → ℝ) → EReal :=
    dualMiddle G (-yStar)
  by_cases hx :
      x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∩ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z)))
  · have hxF : x ∈ bifunctionDomBot (bifunctionInverse F.toFun) := by
      simpa [f, effectiveDomain_primalMiddle] using hx.1
    have hxG : x ∈ bifunctionDom G.toFun := by
      simpa [g, concaveEffectiveDomain_dualMiddle] using
        hx.2
    have hPrimalFinite : ∃ u : Fin m → ℝ, (-((uStar u : ℝ) : EReal)) + F.toFun u x < ⊤ := by
      simp [bifunctionDomBot, bifunctionInverse] at hxF
      rcases hxF with ⟨u, hu⟩
      refine ⟨u, lt_top_iff_ne_top.mpr ?_⟩
      exact EReal.add_ne_top (EReal.coe_ne_top _) hu
    have hDualFinite : ∃ y : Fin p → ℝ, ((yStar y : ℝ) : EReal) + G.toFun x y < ⊤ := by
      simp [bifunctionDom] at hxG
      rcases hxG with ⟨y, hy⟩
      refine ⟨y, lt_top_iff_ne_top.mpr ?_⟩
      exact EReal.add_ne_top (EReal.coe_ne_top _) hy
    rw [ERealConvex.guardedPrimalDifference, ite_eq_left hx]
    simpa [f, g, sub_eq_add_neg] using
      middleReducedObjective_eq_marginalDifference
        (F := F) (G := G) (yStar := yStar) (uStar := uStar) (x := x) hPrimalFinite hDualFinite
  · have hx' :
        x ∉ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f ∨ x ∉ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fun z => -(g z))) := by
      exact not_and_or.mp hx
    rw [ERealConvex.guardedPrimalDifference, ite_eq_right hx]
    rcases hx' with hxF | hxG
    · have hAllTopF : ∀ u : Fin m → ℝ, F.toFun u x = (⊤ : EReal) := by
        intro u
        by_contra hu
        apply hxF
        rw [effectiveDomain_eq]
        refine ⟨by simp, ?_⟩
        have hTerm_ne_top :
            (-((uStar u : ℝ) : EReal)) + F.toFun u x ≠ (⊤ : EReal) := by
          exact EReal.add_ne_top (EReal.coe_ne_top _) hu
        have hlt_top :
            (-((uStar u : ℝ) : EReal)) + F.toFun u x < (⊤ : EReal) :=
          lt_top_iff_ne_top.mpr hTerm_ne_top
        have hle :
            f x ≤ (-((uStar u : ℝ) : EReal)) + F.toFun u x := by
          simpa [f, primalMiddle, bifunctionLeftPairing] using
            (iInf_le (fun u' : Fin m → ℝ => (-((uStar u' : ℝ) : EReal)) + F.toFun u' x) u)
        exact lt_of_le_of_lt hle hlt_top
      rw [middleReducedObjective]
      apply le_antisymm le_top
      refine le_iInf ?_
      intro u
      refine le_iInf ?_
      intro y
      have hG_ne_bot : G.toFun x y ≠ (⊥ : EReal) := G.proper.1 x y
      have hTopInner : F.toFun u x + G.toFun x y = (⊤ : EReal) := by
        simpa [hAllTopF u] using EReal.top_add_of_ne_bot hG_ne_bot
      have hCoeff_ne_bot :
          (((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal))) ≠ (⊥ : EReal) := by
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
      have hTerm :
          ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
              (F.toFun u x + G.toFun x y) =
            (⊤ : EReal) := by
        simp [hTopInner, EReal.add_top_of_ne_bot hCoeff_ne_bot]
      rw [hTerm]
    · have hAllTopG : ∀ y : Fin p → ℝ, G.toFun x y = (⊤ : EReal) := by
        intro y
        by_contra hy
        apply hxG
        rw [effectiveDomain_eq]
        refine ⟨by simp, ?_⟩
        have hTerm_ne_bot :
            ((((-yStar) y : ℝ) : EReal) + (-G.toFun x y)) ≠ (⊥ : EReal) := by
          exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, by simpa using hy⟩
        have hle :
            ((((-yStar) y : ℝ) : EReal) + (-G.toFun x y)) ≤ g x := by
          simpa [g, dualMiddle] using
            (le_iSup (fun y' : Fin p → ℝ => ((((-yStar) y' : ℝ) : EReal) + (-G.toFun x y'))) y)
        have hgx_ne_bot : g x ≠ (⊥ : EReal) := by
          intro hgx_bot
          exact (not_le_of_gt (bot_lt_iff_ne_bot.mpr hTerm_ne_bot))
            (by simpa [hgx_bot] using hle)
        exact lt_top_iff_ne_top.mpr (by
          intro hneg_top
          apply hgx_ne_bot
          simpa using hneg_top)
      rw [middleReducedObjective]
      apply le_antisymm le_top
      refine le_iInf ?_
      intro u
      refine le_iInf ?_
      intro y
      have hF_ne_bot : F.toFun u x ≠ (⊥ : EReal) := F.proper.1 u x
      have hTopInner : F.toFun u x + G.toFun x y = (⊤ : EReal) := by
        simpa [hAllTopG y] using EReal.add_top_of_ne_bot hF_ne_bot
      have hCoeff_ne_bot :
          (((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal))) ≠ (⊥ : EReal) := by
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
      have hTerm :
          ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
              (F.toFun u x + G.toFun x y) =
            (⊤ : EReal) := by
        simp [hTopInner, EReal.add_top_of_ne_bot hCoeff_ne_bot]
      rw [hTerm]

/-- If both bifunction graphs are proper convex, taking the infimum over the outer coordinates
`(u, y)` of `⟨y, y*⟩ - ⟨u, u*⟩ + (F(u, x) + G(x, y))` gives a convex function of the middle coordinate `x`. -/
lemma convexOn_middleReducedObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ))
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (Bifunction.middleReducedObjective F G yStar uStar) := by
  let projTailMap :
      (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin (m + p) → ℝ) :=
    projLamLinearMap (n := n) (m := m + p)
  let projXMap :
      (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    projXLinearMap (n := n) (m := m + p)
  let projUMap :
      (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    (projXLinearMap (n := m) (m := p)).comp projTailMap
  let projYMap :
      (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    (projLamLinearMap (n := m) (m := p)).comp projTailMap
  let packedFMap :
      (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin (m + n) → ℝ) :=
    { toFun := fun w => Fin.append (projUMap w) (projXMap w)
      map_add' := by
        intro w₁ w₂
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projUMap, projTailMap, projXMap, Fin.append_left, Pi.add_apply]
        | right i =>
            simp [projUMap, projTailMap, projXMap, Fin.append_right, Pi.add_apply]
      map_smul' := by
        intro a w
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projUMap, projTailMap, projXMap, Fin.append_left, Pi.smul_apply]
        | right i =>
            simp [projUMap, projTailMap, projXMap, Fin.append_right, Pi.smul_apply] }
  let packedGMap :
      (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin (n + p) → ℝ) :=
    { toFun := fun w => Fin.append (projXMap w) (projYMap w)
      map_add' := by
        intro w₁ w₂
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projYMap, projTailMap, projXMap, Fin.append_left, Pi.add_apply]
        | right i =>
            simp [projYMap, projTailMap, projXMap, Fin.append_right, Pi.add_apply]
      map_smul' := by
        intro a w
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projYMap, projTailMap, projXMap, Fin.append_left, Pi.smul_apply]
        | right i =>
            simp [projYMap, projTailMap, projXMap, Fin.append_right, Pi.smul_apply] }
  let leftObjective : (Fin (n + (m + p)) → ℝ) → EReal :=
    fun w =>
      ((((-uStar) (projUMap w) : ℝ) : EReal)) +
        bifunctionGraphFunction F.toFun (packedFMap w)
  let rightObjective : (Fin (n + (m + p)) → ℝ) → EReal :=
    fun w =>
      ((yStar (projYMap w) : ℝ) : EReal) +
        bifunctionGraphFunction G.toFun (packedGMap w)
  let objective : (Fin (n + (m + p)) → ℝ) → EReal :=
    fun w => rightObjective w + leftObjective w
  have hProjY_surj : Function.Surjective projYMap := by
    intro y
    refine ⟨Fin.append (0 : Fin n → ℝ) (Fin.append (0 : Fin m → ℝ) y), ?_⟩
    ext i
    simp [projYMap, projTailMap, projLamLinearMap, Fin.append_right]
  have hProjU_surj : Function.Surjective projUMap := by
    intro u
    refine ⟨Fin.append (0 : Fin n → ℝ) (Fin.append u (0 : Fin p → ℝ)), ?_⟩
    ext i
    simpa [projUMap, projTailMap, projLamLinearMap, projXLinearMap,
      Fin.append_left, Fin.append_right]
  have hPackedF_surj : Function.Surjective packedFMap := by
    intro z
    refine ⟨Fin.append (fun i : Fin n => z (Fin.natAdd m i))
      (Fin.append (fun i : Fin m => z (Fin.castAdd n i)) (0 : Fin p → ℝ)), ?_⟩
    ext i
    cases i using Fin.addCases with
    | left i =>
        simpa [packedFMap, projUMap, projTailMap, projLamLinearMap, projXLinearMap,
          Fin.append_left, Fin.append_right]
    | right i =>
        simpa [packedFMap, projXMap, projXLinearMap, Fin.append_left] using
          (Fin.append_right
            (u := (fun j : Fin n => z (Fin.natAdd m j)))
            (v := (0 : Fin p → ℝ))
            (i := i))
  have hPackedG_surj : Function.Surjective packedGMap := by
    intro z
    refine ⟨Fin.append (fun i : Fin n => z (Fin.castAdd p i))
      (Fin.append (0 : Fin m → ℝ) (fun j : Fin p => z (Fin.natAdd n j))), ?_⟩
    ext i
    cases i using Fin.addCases with
    | left i =>
        simpa [packedGMap, projXMap, projXLinearMap, Fin.append_left, Fin.append_right]
          using (Fin.append_left
            (u := (fun j : Fin n => z (Fin.castAdd p j)))
            (v := (fun j : Fin p => z (Fin.natAdd n j)))
            (i := i))
    | right i =>
        simpa [packedGMap, projYMap, projTailMap, projLamLinearMap, projXLinearMap,
          Fin.append_left, Fin.append_right] using
          (Fin.append_right
            (u := (0 : Fin m → ℝ))
            (v := (fun j : Fin p => z (Fin.natAdd n j)))
            (i := i))
  have hLinearYProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ))
        (fun w : Fin (n + (m + p)) → ℝ => ((yStar (projYMap w) : ℝ) : EReal)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := projYMap) hProjY_surj
      (LinearMap.properConvexFunctionOn_coe yStar)
  have hLinearUProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ))
        (fun w : Fin (n + (m + p)) → ℝ => ((((-uStar) (projUMap w) : ℝ) : EReal))) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := projUMap) hProjU_surj
      (LinearMap.properConvexFunctionOn_coe (-uStar))
  have hFGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (bifunctionGraphFunction F.toFun) := by
    exact
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction F.toFun) hF_properConvex.2
  have hGGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + p) → ℝ))
        (bifunctionGraphFunction G.toFun) := by
    exact
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction G.toFun) hG_properConvex.2
  have hFProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ))
        (fun w : Fin (n + (m + p)) → ℝ => bifunctionGraphFunction F.toFun (packedFMap w)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := packedFMap) hPackedF_surj hFGraphProper
  have hGProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ))
        (fun w : Fin (n + (m + p)) → ℝ => bifunctionGraphFunction G.toFun (packedGMap w)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := packedGMap) hPackedG_surj hGGraphProper
  have hLeftProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ)) leftObjective := by
    rw [properConvexFunctionOn_iff_effectiveDomain_nonempty_finite]
    refine ⟨?_, ?_, ?_⟩
    · simpa [leftObjective] using convexFunctionOn_add_of_proper hLinearUProper hFProper
    · have hFProper' :=
          (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
            (S := (Set.univ : Set (Fin (n + (m + p)) → ℝ)))
            (f := fun w : Fin (n + (m + p)) → ℝ => bifunctionGraphFunction F.toFun (packedFMap w))).1 hFProper
      rcases hFProper'.2.1 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [effectiveDomain_eq]
      refine ⟨by simp, ?_⟩
      have hwFinite := hFProper'.2.2 w hw
      have hCoeff_ne_top : ((((-uStar) (projUMap w) : ℝ) : EReal)) ≠ (⊤ : EReal) := by simp
      have hGraph_lt_top : bifunctionGraphFunction F.toFun (packedFMap w) < (⊤ : EReal) :=
        lt_top_iff_ne_top.mpr hwFinite.2
      exact EReal.add_lt_top hCoeff_ne_top (ne_of_lt hGraph_lt_top)
    · intro w hw
      rw [effectiveDomain_eq] at hw
      have hCoeff_ne_bot : ((((-uStar) (projUMap w) : ℝ) : EReal)) ≠ (⊥ : EReal) := by simp
      have hGraph_ne_bot : bifunctionGraphFunction F.toFun (packedFMap w) ≠ (⊥ : EReal) :=
        hFProper.2.2 w (by simp)
      have hSum_ne_top : leftObjective w ≠ (⊤ : EReal) :=
        (lt_top_iff_ne_top.mp hw.2)
      exact ⟨EReal.add_ne_bot_iff.mpr ⟨hCoeff_ne_bot, hGraph_ne_bot⟩, hSum_ne_top⟩
  have hRightProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ)) rightObjective := by
    rw [properConvexFunctionOn_iff_effectiveDomain_nonempty_finite]
    refine ⟨?_, ?_, ?_⟩
    · simpa [rightObjective] using convexFunctionOn_add_of_proper hLinearYProper hGProper
    · have hGProper' :=
          (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
            (S := (Set.univ : Set (Fin (n + (m + p)) → ℝ)))
            (f := fun w : Fin (n + (m + p)) → ℝ => bifunctionGraphFunction G.toFun (packedGMap w))).1 hGProper
      rcases hGProper'.2.1 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [effectiveDomain_eq]
      refine ⟨by simp, ?_⟩
      have hwFinite := hGProper'.2.2 w hw
      have hCoeff_ne_top : (((yStar (projYMap w) : ℝ) : EReal)) ≠ (⊤ : EReal) := by simp
      have hGraph_lt_top : bifunctionGraphFunction G.toFun (packedGMap w) < (⊤ : EReal) :=
        lt_top_iff_ne_top.mpr hwFinite.2
      exact EReal.add_lt_top hCoeff_ne_top (ne_of_lt hGraph_lt_top)
    · intro w hw
      rw [effectiveDomain_eq] at hw
      have hCoeff_ne_bot : (((yStar (projYMap w) : ℝ) : EReal)) ≠ (⊥ : EReal) := by simp
      have hGraph_ne_bot : bifunctionGraphFunction G.toFun (packedGMap w) ≠ (⊥ : EReal) :=
        hGProper.2.2 w (by simp)
      have hSum_ne_top : rightObjective w ≠ (⊤ : EReal) :=
        (lt_top_iff_ne_top.mp hw.2)
      exact ⟨EReal.add_ne_bot_iff.mpr ⟨hCoeff_ne_bot, hGraph_ne_bot⟩, hSum_ne_top⟩
  have hObjectiveConv :
      ConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ)) objective := by
    exact convexFunctionOn_add_of_proper hRightProper hLeftProper
  have hFiberConv :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x : Fin n → ℝ =>
          sInf {r : EReal |
            ∃ w : Fin (n + (m + p)) → ℝ, projXMap w = x ∧ r = objective w}) := by
    simpa using
      (convexFunctionOn_inf_fiber_linearMap (A := projXMap) (h := objective) hObjectiveConv)
  have hEq :
      (fun x : Fin n → ℝ =>
        sInf {r : EReal |
          ∃ w : Fin (n + (m + p)) → ℝ, projXMap w = x ∧ r = objective w}) =
        Bifunction.middleReducedObjective F G yStar uStar := by
    let H : (Fin n → ℝ) → (Fin (m + p) → ℝ) → EReal :=
      fun x q =>
        ((yStar (projLamLinearMap (n := m) (m := p) q) : ℝ) : EReal) +
          (-((uStar (projXLinearMap (n := m) (m := p) q) : ℝ) : EReal)) +
            (F.toFun (projXLinearMap (n := m) (m := p) q) x +
              G.toFun x (projLamLinearMap (n := m) (m := p) q))
    have hproj : projectionLinearMap (Nat.le_add_right n (m + p)) = projXMap := by
      ext w i
      rfl
    have hobj : bifunctionGraphFunction H = objective := by
      funext w
      have hU :
          projXLinearMap (n := m) (m := p) (projLamLinearMap (n := n) (m := m + p) w) =
            projUMap w := by
        rfl
      have hY :
          projLamLinearMap (n := m) (m := p) (projLamLinearMap (n := n) (m := m + p) w) =
            projYMap w := by
        rfl
      have hFGraph :
          bifunctionGraphFunction F.toFun (packedFMap w) =
            F.toFun (projUMap w) (projXMap w) := by
        simp [packedFMap, bifunctionGraphFunction]
      have hGGraph :
          bifunctionGraphFunction G.toFun (packedGMap w) =
            G.toFun (projXMap w) (projYMap w) := by
        simp [packedGMap, bifunctionGraphFunction]
      calc
        bifunctionGraphFunction H w
            = ((yStar (projYMap w) : ℝ) : EReal) + (-((uStar (projUMap w) : ℝ) : EReal)) +
                (F.toFun (projUMap w) (projXMap w) + G.toFun (projXMap w) (projYMap w)) := by
                  change
                    ((yStar (projLamLinearMap (n := m) (m := p) (projLamLinearMap (n := n) (m := m + p) w)) : ℝ) : EReal) +
                      (-((uStar (projXLinearMap (n := m) (m := p) (projLamLinearMap (n := n) (m := m + p) w)) : ℝ) : EReal)) +
                        (F.toFun (projXLinearMap (n := m) (m := p) (projLamLinearMap (n := n) (m := m + p) w))
                          (projXLinearMap (n := n) (m := m + p) w) +
                          G.toFun (projXLinearMap (n := n) (m := m + p) w)
                            (projLamLinearMap (n := m) (m := p) (projLamLinearMap (n := n) (m := m + p) w))) = _
                  rw [hU, hY]
        _ = objective w := by
              have hReassoc :
                  ((yStar (projYMap w) : ℝ) : EReal) + (-((uStar (projUMap w) : ℝ) : EReal)) +
                    (F.toFun (projUMap w) (projXMap w) + G.toFun (projXMap w) (projYMap w)) =
                  (((yStar (projYMap w) : ℝ) : EReal) + G.toFun (projXMap w) (projYMap w)) +
                    (((-((uStar (projUMap w) : ℝ) : EReal))) + F.toFun (projUMap w) (projXMap w)) := by
                let a : EReal := ((yStar (projYMap w) : ℝ) : EReal)
                let b : EReal := -((uStar (projUMap w) : ℝ) : EReal)
                let c : EReal := F.toFun (projUMap w) (projXMap w)
                let d : EReal := G.toFun (projXMap w) (projYMap w)
                have hTail : b + (c + d) = d + (b + c) := by
                  rw [← add_assoc, add_comm (b + c) d]
                simpa [a, b, c, d, add_assoc] using congrArg (fun t : EReal => a + t) hTail
              simpa [objective, rightObjective, leftObjective, hFGraph, hGGraph] using hReassoc
    funext x
    calc
      sInf {r : EReal | ∃ w : Fin (n + (m + p)) → ℝ, projXMap w = x ∧ r = objective w}
          = sInf {r : EReal | ∃ w : Fin (n + (m + p)) → ℝ,
              projectionLinearMap (Nat.le_add_right n (m + p)) w = x ∧
                r = bifunctionGraphFunction H w} := by
            congr
            ext r
            constructor
            · rintro ⟨w, hw, hr⟩
              exact ⟨w, by simpa [hproj] using hw, by simpa [hobj] using hr⟩
            · rintro ⟨w, hw, hr⟩
              exact ⟨w, by simpa [hproj] using hw, by simpa [hobj] using hr⟩
      _ = sInf (Set.range (fun q : Fin (m + p) → ℝ => H x q)) := by
            rw [projectionFiber_eq_sectionRange H x]
      _ = (⨅ q : Fin (m + p) → ℝ, H x q) := by rw [sInf_range]
      _ = (⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ, H x (Fin.append u y)) := by
            refine le_antisymm ?_ ?_
            · refine le_iInf ?_
              intro u
              refine le_iInf ?_
              intro y
              exact iInf_le (fun q : Fin (m + p) → ℝ => H x q) (Fin.append u y)
            · refine le_iInf ?_
              intro q
              exact le_trans
                (iInf_le (fun u : Fin m → ℝ => ⨅ y : Fin p → ℝ, H x (Fin.append u y))
                  (projXLinearMap (n := m) (m := p) q))
                (by
                  refine le_trans
                    (iInf_le (fun y : Fin p → ℝ =>
                      H x (Fin.append (projXLinearMap (n := m) (m := p) q) y))
                      (projLamLinearMap (n := m) (m := p) q)) ?_
                  simp [H, projXLinearMap, projLamLinearMap, LinearMap.funLeft, Function.comp_def])
      _ = Bifunction.middleReducedObjective F G yStar uStar x := by
            rw [Bifunction.middleReducedObjective]
            refine iInf_congr ?_
            intro u
            refine iInf_congr ?_
            intro y
            change
              ((yStar (projLamLinearMap (n := m) (m := p) (Fin.append u y)) : ℝ) : EReal) +
                (-((uStar (projXLinearMap (n := m) (m := p) (Fin.append u y)) : ℝ) : EReal)) +
                  (F.toFun (projXLinearMap (n := m) (m := p) (Fin.append u y)) x +
                    G.toFun x (projLamLinearMap (n := m) (m := p) (Fin.append u y))) =
              ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + (F.toFun u x + G.toFun x y)
            simp [projXLinearMap, projLamLinearMap, LinearMap.funLeft, Function.comp_def]
  simpa [hEq] using hFiberConv

/-- The shifted middle reduction with the first coordinate block interpreted as the shift `z`
and the second as the middle variable `x`. In the kernel `G`, the middle variable becomes `x + z`. -/
noncomputable def packedShiftedMiddleReducedObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) : (Fin (n + n) → ℝ) → EReal :=
  bifunctionGraphFunction (Bifunction.shiftedMiddleReducedObjective F G yStar uStar)

/-- Evaluating the packed shifted middle reduction on concatenated coordinates recovers the
curried value at the shift `z` and the middle coordinate `x`. -/
lemma packedShiftedMiddleReducedObjective_append
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ))
    (z x : Fin n → ℝ) :
    packedShiftedMiddleReducedObjective F G yStar uStar
        (Fin.append z x) =
      Bifunction.shiftedMiddleReducedObjective F G yStar uStar z x := by
  change Bifunction.shiftedMiddleReducedObjective F G yStar uStar
    (projXLinearMap (n := n) (m := n) (Fin.append z x))
    (projLamLinearMap (n := n) (m := n) (Fin.append z x)) = _
  rw [projXLinearMap_append, projLamLinearMap_append]

/-- For proper convex factor graphs, the shifted middle reduction is jointly convex on the
concatenated shift and middle coordinates. -/
lemma convexOn_packedShiftedMiddleReducedObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ))
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    ConvexFunctionOn (Set.univ : Set (Fin (n + n) → ℝ))
      (packedShiftedMiddleReducedObjective F G yStar uStar) := by
  let xProj : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    projLamLinearMap (n := n) (m := n)
  let shiftZX : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun zx i => zx (Fin.castAdd n i) + zx (Fin.natAdd n i)
      map_add' := by
        intro z1 z2
        ext i
        simp [Pi.add_apply, add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro a z
        ext i
        simp [Pi.smul_apply, mul_add] }
  let Fpacked : FiberwiseProperConvexBifunction m (n + n) :=
    { toFun := fun u zx => F.toFun u (xProj zx)
      proper := by
        constructor
        · intro u zx
          exact F.proper.1 u (xProj zx)
        · rcases F.proper.2 with ⟨u, x, hx⟩
          refine ⟨u, Fin.append (0 : Fin n → ℝ) x, ?_⟩
          have hxProj : xProj (Fin.append (0 : Fin n → ℝ) x) = x := by
            ext i
            simpa [xProj, projLamLinearMap] using
              (Fin.append_right (u := (0 : Fin n → ℝ)) (v := x) (i := i))
          simpa [hxProj] using hx
      convex := by
        intro u
        exact is_convex_function_precompose_linearMap xProj (g := F.toFun u) (F.convex u) }
  let Gpacked : FiberwiseProperConvexBifunction (n + n) p :=
    { toFun := fun zx y => G.toFun (shiftZX zx) y
      proper := by
        constructor
        · intro zx y
          exact G.proper.1 (shiftZX zx) y
        · rcases G.proper.2 with ⟨x, y, hy⟩
          refine ⟨Fin.append (0 : Fin n → ℝ) x, y, ?_⟩
          have hShift : shiftZX (Fin.append (0 : Fin n → ℝ) x) = x := by
            ext i
            simp [shiftZX, Fin.append_left]
            simpa using (Fin.append_right (u := (0 : Fin n → ℝ)) (v := x) (i := i))
          simpa [hShift] using hy
      convex := by
        intro zx
        exact G.convex (shiftZX zx) }
  have hFpacked_properConvex : ProperConvexBifunction Fpacked.toFun := by
    let graphMap : (Fin (m + (n + n)) → ℝ) →ₗ[ℝ] (Fin (m + n) → ℝ) :=
      { toFun := fun w =>
          Fin.append
            (projXLinearMap (n := m) (m := n + n) w)
            (xProj (projLamLinearMap (n := m) (m := n + n) w))
        map_add' := by
          intro w₁ w₂
          ext i
          cases i using Fin.addCases with
          | left i =>
              simp [xProj, projXLinearMap, projLamLinearMap, Fin.append_left, Pi.add_apply]
          | right i =>
              simp [xProj, projXLinearMap, projLamLinearMap, Fin.append_right, Pi.add_apply]
        map_smul' := by
          intro a w
          ext i
          cases i using Fin.addCases with
          | left i =>
              simp [xProj, projXLinearMap, projLamLinearMap, Fin.append_left, Pi.smul_apply]
          | right i =>
              simp [xProj, projXLinearMap, projLamLinearMap, Fin.append_right, Pi.smul_apply] }
    have hGraphMap_surj : Function.Surjective graphMap := by
      intro z
      refine ⟨Fin.append (projXLinearMap (n := m) (m := n) z)
        (Fin.append (0 : Fin n → ℝ) (projLamLinearMap (n := m) (m := n) z)), ?_⟩
      ext i
      cases i using Fin.addCases with
      | left i =>
          simp [graphMap, xProj, projXLinearMap, projLamLinearMap, Fin.append_left]
      | right i =>
          simpa [graphMap, xProj, projXLinearMap, projLamLinearMap, LinearMap.funLeft, Function.comp_def, Fin.append_left] using
            (Fin.append_right
              (u := (0 : Fin n → ℝ))
              (v := (fun j : Fin n => z (Fin.natAdd m j)))
              (i := i))
    have hBase :
        ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
          (bifunctionGraphFunction F.toFun) :=
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction F.toFun) hF_properConvex.2
    have hGraphProperOn :
        ProperConvexFunctionOn (Set.univ : Set (Fin (m + (n + n)) → ℝ))
          (bifunctionGraphFunction Fpacked.toFun) := by
      convert properConvexFunctionOn_precomp_linearMap_surjective
        (A := graphMap) hGraphMap_surj hBase using 1
      funext w
      simp only [Fpacked, bifunctionGraphFunction, graphMap, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_left, Fin.append_right]
      rfl
    refine ⟨?_, ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ _ hGraphProperOn⟩
    simpa [ConvexBifunction, ConvexFunction] using hGraphProperOn.1
  have hGpacked_properConvex : ProperConvexBifunction Gpacked.toFun := by
    let graphMap : (Fin ((n + n) + p) → ℝ) →ₗ[ℝ] (Fin (n + p) → ℝ) :=
      { toFun := fun w =>
          Fin.append
            (shiftZX (projXLinearMap (n := n + n) (m := p) w))
            (projLamLinearMap (n := n + n) (m := p) w)
        map_add' := by
          intro w₁ w₂
          ext i
          cases i using Fin.addCases with
          | left i =>
              simp [shiftZX, projXLinearMap, projLamLinearMap, Fin.append_left, Pi.add_apply,
                add_assoc, add_left_comm, add_comm]
          | right i =>
              simp [shiftZX, projXLinearMap, projLamLinearMap, Fin.append_right, Pi.add_apply]
        map_smul' := by
          intro a w
          ext i
          cases i using Fin.addCases with
          | left i =>
              simp [shiftZX, projXLinearMap, projLamLinearMap, Fin.append_left, Pi.smul_apply,
                mul_add]
          | right i =>
              simp [shiftZX, projXLinearMap, projLamLinearMap, Fin.append_right, Pi.smul_apply] }
    have hGraphMap_surj : Function.Surjective graphMap := by
      intro z
      refine ⟨Fin.append
        (Fin.append (0 : Fin n → ℝ) (projXLinearMap (n := n) (m := p) z))
        (projLamLinearMap (n := n) (m := p) z), ?_⟩
      ext i
      cases i using Fin.addCases with
      | left i =>
          simpa [graphMap, shiftZX, projXLinearMap, projLamLinearMap, LinearMap.funLeft, Function.comp_def, Fin.append_left] using
            (Fin.append_right
              (u := (0 : Fin n → ℝ))
              (v := (fun j : Fin n => z (Fin.castAdd p j)))
              (i := i))
      | right i =>
          simp [graphMap, shiftZX, projXLinearMap, projLamLinearMap, Fin.append_left,
            Fin.append_right]
    have hBase :
        ProperConvexFunctionOn (Set.univ : Set (Fin (n + p) → ℝ))
          (bifunctionGraphFunction G.toFun) :=
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction G.toFun) hG_properConvex.2
    have hGraphProperOn :
        ProperConvexFunctionOn (Set.univ : Set (Fin ((n + n) + p) → ℝ))
          (bifunctionGraphFunction Gpacked.toFun) := by
      change ProperConvexFunctionOn Set.univ
        (fun x => G.toFun (shiftZX (projXLinearMap (n := n + n) (m := p) x))
          (projLamLinearMap (n := n + n) (m := p) x))
      convert properConvexFunctionOn_precomp_linearMap_surjective
        (A := graphMap) hGraphMap_surj hBase using 1
      funext w
      simp only [bifunctionGraphFunction, graphMap, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_left, Fin.append_right]
    refine ⟨?_, ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ _ hGraphProperOn⟩
    simpa [ConvexBifunction, ConvexFunction] using hGraphProperOn.1
  have hEqPacked :
      Bifunction.middleReducedObjective Fpacked Gpacked yStar uStar =
        packedShiftedMiddleReducedObjective F G yStar uStar := by
    funext zx
    rw [Bifunction.middleReducedObjective,
      packedShiftedMiddleReducedObjective, bifunctionGraphFunction,
      Bifunction.shiftedMiddleReducedObjective]
    refine iInf_congr ?_
    intro u
    refine iInf_congr ?_
    intro y
    have hShiftEq :
        shiftZX zx =
          projLamLinearMap (n := n) (m := n) zx + projXLinearMap (n := n) (m := n) zx := by
      ext i
      simp [shiftZX, Pi.add_apply, add_comm]
    change
      ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
          (F.toFun u (xProj zx) + G.toFun (shiftZX zx) y) =
        ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
          (F.toFun u (xProj zx) +
            G.toFun (xProj zx + projXLinearMap (n := n) (m := n) zx) y)
    rw [hShiftEq]
  simpa [← hEqPacked] using
    (convexOn_middleReducedObjective
      (F := Fpacked) (G := Gpacked) (yStar := yStar) (uStar := uStar)
      hFpacked_properConvex hGpacked_properConvex)

/-- Supremal composition of the adjoints is the Fenchel dual supremum over all coordinate slopes
for the two middle marginals at the reversed outer slopes. -/
lemma composeSup_adjoint_eq_fenchelDualSupremum
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionComposeSupGeneric (bifunctionAdjoint F.toFun) (bifunctionAdjoint G.toFun)
        yStar uStar =
      ⨆ xStar : Fin n → ℝ,
        ERealConvex.fenchelDualObjective
          (Bifunction.primalMiddle F (-uStar))
          (Bifunction.dualMiddle G (-yStar)) xStar := by
  rw [composeSup_adjoint_eq_iSup_fenchelDualObjective]
  refine le_antisymm (iSup_le fun xStar => le_iSup _ _) ?_
  refine iSup_le fun xStar => ?_
  simpa using
    (le_iSup (fun z : Module.Dual ℝ (Fin n → ℝ) =>
      ERealConvex.fenchelDualObjective
        (Bifunction.primalMiddle F (-uStar))
        (Bifunction.dualMiddle G (-yStar))
        (-((dotProductEquiv ℝ (Fin n)).symm z)))
      (dotProductEquiv ℝ (Fin n) (-xStar)))

/-- The supremal composition of the adjoints of two compatible fiberwise proper convex
bifunctions is bounded above by the adjoint of their infimal composition. -/
lemma composeSup_adjoint_le_adjoint_compose
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionComposeSupGeneric (bifunctionAdjoint F.toFun) (bifunctionAdjoint G.toFun) yStar uStar ≤
      bifunctionAdjoint (bifunctionCompose G F) yStar uStar := by
  rw [bifunctionComposeSupGeneric, bifunctionAdjoint]
  refine iSup_le ?_
  intro xStar
  refine le_iInf ?_
  intro u
  refine le_iInf ?_
  intro y
  let c : ℝ := yStar y - uStar u
  have hPointwise :
      bifunctionAdjoint F.toFun xStar uStar + bifunctionAdjoint G.toFun yStar xStar ≤
        ⨅ x : Fin n → ℝ, ((c : EReal) + (F.toFun u x + G.toFun x y)) := by
    -- Compare both adjoint terms against the same primal triple `(u, x, y)`.
    refine le_iInf ?_
    intro x
    have hFterm :
        bifunctionAdjoint F.toFun xStar uStar ≤
          ((xStar x : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + F.toFun u x := by
      rw [bifunctionAdjoint]
      refine iInf_le_of_le u ?_
      exact iInf_le_of_le x le_rfl
    have hGterm :
        bifunctionAdjoint G.toFun yStar xStar ≤
          ((yStar y : ℝ) : EReal) + (-((xStar x : ℝ) : EReal)) + G.toFun x y := by
      rw [bifunctionAdjoint]
      refine iInf_le_of_le x ?_
      exact iInf_le_of_le y le_rfl
    have hSum :
        bifunctionAdjoint F.toFun xStar uStar + bifunctionAdjoint G.toFun yStar xStar ≤
          (((xStar x : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + F.toFun u x) +
            (((yStar y : ℝ) : EReal) + (-((xStar x : ℝ) : EReal)) + G.toFun x y) :=
      add_le_add hFterm hGterm
    refine hSum.trans ?_
    have hReassoc :
        (((xStar x : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) + F.toFun u x) +
            (((yStar y : ℝ) : EReal) + (-((xStar x : ℝ) : EReal)) + G.toFun x y) =
          ((((xStar x : ℝ) : EReal) + (-((xStar x : ℝ) : EReal))) +
              (((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)))) +
            (F.toFun u x + G.toFun x y) := by
      simp [add_assoc, add_left_comm, add_comm]
    have hCancel :
        ((xStar x : ℝ) : EReal) + (-((xStar x : ℝ) : EReal) + ((yStar y : ℝ) : EReal)) =
          ((yStar y : ℝ) : EReal) := by
      change (((xStar x : ℝ) + (-(xStar x) + yStar y) : ℝ) : EReal) = ((yStar y : ℝ) : EReal)
      ring_nf
    have hCancel' :
        ((xStar x : ℝ) : EReal) + (-((xStar x : ℝ) : EReal)) + ((yStar y : ℝ) : EReal) =
          ((yStar y : ℝ) : EReal) := by
      change (((xStar x : ℝ) + (-(xStar x)) + yStar y : ℝ) : EReal) = ((yStar y : ℝ) : EReal)
      ring_nf
    rw [hReassoc]
    simp [hCancel', c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hRewrite :
      (⨅ x : Fin n → ℝ, ((c : EReal) + (F.toFun u x + G.toFun x y))) =
        ((c : EReal) + ⨅ x : Fin n → ℝ, (F.toFun u x + G.toFun x y)) := by
    -- Pull the finite real constant out of the infimum over the eliminated middle variable.
    symm
    exact
      EReal.real_add_iInf c
        (fun x : Fin n → ℝ => F.toFun u x + G.toFun x y)
  simpa [c, bifunctionCompose, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hPointwise.trans_eq hRewrite

/-- The adjoint of an infimal composition is a threefold infimum over the input, output, and
middle coordinates, in that order, with the outer dual pairings added to the factor values. -/
lemma adjoint_compose_eq_iInf_triple
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionAdjoint (bifunctionCompose G F) yStar uStar =
      ⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ, ⨅ x : Fin n → ℝ,
        ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
          (F.toFun u x + G.toFun x y) := by
  simp [bifunctionAdjoint, bifunctionCompose]
  refine iInf_congr ?_
  intro u
  refine iInf_congr ?_
  intro y
  let c : ℝ := yStar y - uStar u
  calc
    (((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
        ⨅ x : Fin n → ℝ, (F.toFun u x + G.toFun x y)) =
      ((c : EReal) + ⨅ x : Fin n → ℝ, (F.toFun u x + G.toFun x y)) := by
        simp [c, sub_eq_add_neg, add_left_comm, add_comm]
    _ = ⨅ x : Fin n → ℝ, ((c : EReal) + (F.toFun u x + G.toFun x y)) := by
          exact
            EReal.real_add_iInf c
              (fun x : Fin n → ℝ => F.toFun u x + G.toFun x y)
    _ = ⨅ x : Fin n → ℝ,
          ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
            (F.toFun u x + G.toFun x y) := by
          refine iInf_congr ?_
          intro x
          simp [c, sub_eq_add_neg, add_assoc, add_comm]

/-- The threefold infimum for the adjoint of an infimal composition can be taken first over the
outer coordinates for each fixed middle coordinate, then over the middle coordinate. -/
lemma adjoint_compose_eq_iInf_middleFirst
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionAdjoint (bifunctionCompose G F) yStar uStar =
      ⨅ x : Fin n → ℝ, ⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ,
        ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
          (F.toFun u x + G.toFun x y) := by
  calc
    bifunctionAdjoint (bifunctionCompose G F) yStar uStar =
        ⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ, ⨅ x : Fin n → ℝ,
          ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
            (F.toFun u x + G.toFun x y) :=
      adjoint_compose_eq_iInf_triple F G yStar uStar
    _ = ⨅ u : Fin m → ℝ, ⨅ x : Fin n → ℝ, ⨅ y : Fin p → ℝ,
          ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
            (F.toFun u x + G.toFun x y) := by
          refine iInf_congr ?_
          intro u
          rw [iInf_comm]
    _ = ⨅ x : Fin n → ℝ, ⨅ u : Fin m → ℝ, ⨅ y : Fin p → ℝ,
          ((yStar y : ℝ) : EReal) + (-((uStar u : ℝ) : EReal)) +
            (F.toFun u x + G.toFun x y) := by
          rw [iInf_comm]

/-- The adjoint of an infimal composition is the infimum of its reduced objective over the
middle coordinate. -/
lemma adjoint_compose_eq_iInf_middleReducedObjective
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionAdjoint (bifunctionCompose G F) yStar uStar =
      ⨅ x : Fin n → ℝ, Bifunction.middleReducedObjective F G yStar uStar x := by
  simpa [Bifunction.middleReducedObjective] using
    adjoint_compose_eq_iInf_middleFirst F G yStar uStar

/-- The adjoint of an infimal composition is the Fenchel primal infimum of the two middle
marginals at the negated input and output slopes, using their guarded primal difference. -/
lemma adjoint_compose_eq_fenchelPrimalInfimum
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (yStar : Module.Dual ℝ (Fin p → ℝ))
    (uStar : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionAdjoint (bifunctionCompose G F) yStar uStar =
      ⨅ x : Fin n → ℝ, ERealConvex.guardedPrimalDifference
        (Bifunction.primalMiddle F (-uStar))
        (Bifunction.dualMiddle G (-yStar)) x := by
  rw [adjoint_compose_eq_iInf_middleReducedObjective]
  refine iInf_congr ?_
  intro x
  exact Bifunction.middleReducedObjective_eq_guardedPrimalDifference
    (F := F) (G := G) (yStar := yStar) (uStar := uStar) (x := x)

/-- The graph of infimal composition is obtained by taking the infimum of `F(u, x) + G(x, y)`
over the middle block `x` with the two outer coordinate blocks held fixed. -/
lemma infFiber_packedCompositionObjective_eq_graphFunction_compose
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p) :
    (fun z : Fin (m + p) → ℝ =>
        sInf {r : EReal |
          ∃ w : Fin (n + (m + p)) → ℝ,
            projLamLinearMap (n := n) (m := m + p) w = z ∧
              r = Bifunction.packedCompositionObjective F G w}) =
      bifunctionGraphFunction (bifunctionCompose G F) := by
  funext z
  have hset :
      {r : EReal |
          ∃ w : Fin (n + (m + p)) → ℝ,
            projLamLinearMap (n := n) (m := m + p) w = z ∧
              r = Bifunction.packedCompositionObjective F G w} =
        Set.range (fun x : Fin n → ℝ =>
          F.toFun (projXLinearMap (n := m) (m := p) z) x +
            G.toFun x (projLamLinearMap (n := m) (m := p) z)) := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨projXLinearMap (n := n) (m := m + p) w, ?_⟩
      simp [Bifunction.packedCompositionObjective,
        Bifunction.compositionObjective, hw]
    · rintro ⟨x, rfl⟩
      refine ⟨Fin.append x z, ?_, ?_⟩
      · ext i
        simp [projLamLinearMap]
      · simp [Bifunction.packedCompositionObjective,
          Bifunction.compositionObjective, projXLinearMap, projLamLinearMap,
          LinearMap.funLeft, Function.comp_def]
  rw [hset, sInf_range, bifunctionGraphFunction, bifunctionCompose]
  simp [projXLinearMap, projLamLinearMap, LinearMap.funLeft, Function.comp_def]

/-- If the graphs of both factors are proper convex, the graph of their infimal composition has
a convex real-height epigraph. -/
lemma convexBifunction_compose
    {m n p : Nat} (F : FiberwiseProperConvexBifunction m n)
    (G : FiberwiseProperConvexBifunction n p)
    (hF_properConvex : ProperConvexBifunction F.toFun)
    (hG_properConvex : ProperConvexBifunction G.toFun) :
    ConvexBifunction (bifunctionCompose G F) := by
  let tripleObjective : (Fin (n + (m + p)) → ℝ) → EReal :=
    Bifunction.packedCompositionObjective F G
  let packedFMap : (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin (m + n) → ℝ) :=
    { toFun := fun w =>
        Fin.append
          (projXLinearMap (n := m) (m := p)
            (projLamLinearMap (n := n) (m := m + p) w))
          (projXLinearMap (n := n) (m := m + p) w)
      map_add' := by
        intro w₁ w₂
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_left, Pi.add_apply]
        | right i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_right, Pi.add_apply]
      map_smul' := by
        intro a w
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_left, Pi.smul_apply]
        | right i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_right, Pi.smul_apply] }
  let packedGMap : (Fin (n + (m + p)) → ℝ) →ₗ[ℝ] (Fin (n + p) → ℝ) :=
    { toFun := fun w =>
        Fin.append
          (projXLinearMap (n := n) (m := m + p) w)
          (projLamLinearMap (n := m) (m := p)
            (projLamLinearMap (n := n) (m := m + p) w))
      map_add' := by
        intro w₁ w₂
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_left, Pi.add_apply]
        | right i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_right, Pi.add_apply]
      map_smul' := by
        intro a w
        ext i
        cases i using Fin.addCases with
        | left i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_left, Pi.smul_apply]
        | right i =>
            simp [projLamLinearMap, projXLinearMap, Fin.append_right, Pi.smul_apply] }
  have hPackedF_surj : Function.Surjective packedFMap := by
    intro z
    refine ⟨Fin.append (fun j : Fin n => z (Fin.natAdd m j))
      (Fin.append (fun i : Fin m => z (Fin.castAdd n i)) (0 : Fin p → ℝ)), ?_⟩
    ext i
    cases i using Fin.addCases with
    | left i =>
        simp [packedFMap, projLamLinearMap, projXLinearMap, Fin.append_left]
    | right i =>
        simp [packedFMap, projLamLinearMap, projXLinearMap, Fin.append_right]
  have hPackedG_surj : Function.Surjective packedGMap := by
    intro z
    refine ⟨Fin.append (fun i : Fin n => z (Fin.castAdd p i))
      (Fin.append (0 : Fin m → ℝ) (fun j : Fin p => z (Fin.natAdd n j))), ?_⟩
    ext i
    cases i using Fin.addCases with
    | left i =>
        simp [packedGMap, projLamLinearMap, projXLinearMap, Fin.append_left]
    | right i =>
        simp [packedGMap, projLamLinearMap, projXLinearMap, Fin.append_right]
  have hFGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (bifunctionGraphFunction F.toFun) := by
    exact
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction F.toFun) hF_properConvex.2
  have hGGraphProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + p) → ℝ))
        (bifunctionGraphFunction G.toFun) := by
    exact
      ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
        (f := bifunctionGraphFunction G.toFun) hG_properConvex.2
  have hLiftedFProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ))
        (fun w => bifunctionGraphFunction F.toFun (packedFMap w)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := packedFMap) hPackedF_surj hFGraphProper
  have hLiftedGProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ))
        (fun w => bifunctionGraphFunction G.toFun (packedGMap w)) := by
    exact properConvexFunctionOn_precomp_linearMap_surjective
      (A := packedGMap) hPackedG_surj hGGraphProper
  have hTripleConv :
      ConvexFunctionOn (Set.univ : Set (Fin (n + (m + p)) → ℝ)) tripleObjective := by
    have hConv := convexFunctionOn_add_of_proper
      (n := n + (m + p)) hLiftedFProper hLiftedGProper
    convert hConv using 1
    funext w
    simp only [tripleObjective, Bifunction.packedCompositionObjective,
      Bifunction.compositionObjective, packedFMap, packedGMap,
      bifunctionGraphFunction, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]
  have hFiberConv :
      ConvexFunctionOn (Set.univ : Set (Fin (m + p) → ℝ))
        (fun z : Fin (m + p) → ℝ =>
          sInf {r : EReal |
            ∃ w : Fin (n + (m + p)) → ℝ,
              projLamLinearMap (n := n) (m := m + p) w = z ∧ r = tripleObjective w}) := by
    simpa using
      (convexFunctionOn_inf_fiber_linearMap (A := projLamLinearMap (n := n) (m := m + p))
        (h := tripleObjective) hTripleConv)
  have hGraphEq :
      (fun z : Fin (m + p) → ℝ =>
        sInf {r : EReal |
          ∃ w : Fin (n + (m + p)) → ℝ,
            projLamLinearMap (n := n) (m := m + p) w = z ∧ r = tripleObjective w}) =
        bifunctionGraphFunction (bifunctionCompose G F) := by
    simpa [tripleObjective] using infFiber_packedCompositionObjective_eq_graphFunction_compose F G
  have hGraphConv :
      ConvexFunctionOn (Set.univ : Set (Fin (m + p) → ℝ))
        (bifunctionGraphFunction (bifunctionCompose G F)) := by
    simpa [hGraphEq] using hFiberConv
  simpa [ConvexBifunction, ConvexFunction] using hGraphConv

end Bifunction
