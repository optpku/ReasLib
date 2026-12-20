/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SignedInverseAdjoint.Biconjugate
public import ReasLib.Analysis.Convex.ProperFunctionOn.Univ
public import ReasLib.Analysis.Convex.FunctionClosure.LowerSemicontinuous
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Conjugate.Sum
import ReasLib.Analysis.Convex.FunctionOnOperations
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Data.EReal.Infimum
import ReasLib.LinearAlgebra.CoordinateProjection
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted images of convex bifunctions

`Bifunction.image F f` takes the infimum of `f u + F u x` over the parameter
`u` at each output `x`. For a jointly proper convex kernel and a proper convex
weight on finite-dimensional real coordinate spaces, this partial infimum is convex.

When the relative interiors of the weight's effective domain and the kernel's
parameter domain intersect, the Fenchel conjugate is the image of the conjugate
weight under the signed inverse adjoint, and the dual infimum is attained. For
lower semicontinuous data, the corresponding condition on the dual domains gives
lower semicontinuity and attainment of the primal image and identifies its conjugate
with the lower semicontinuous closure of the dual image.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- The weighted image of a kernel takes the infimum over the parameter of the sum of
the weight and the kernel value. -/
noncomputable def image {U X : Type*} (F : U → X → EReal) (f : U → EReal) : X → EReal :=
  fun x ↦ ⨅ u, f u + F u x

/-- The weight appears as the first summand in the defining infimum of the image. -/
theorem image_apply {U X : Type*} (F : U → X → EReal) (f : U → EReal) (x : X) :
    image F f x = ⨅ u, f u + F u x :=
  rfl

/-- The weighted image is convex when the weight and the uncurried kernel are both proper
convex. This follows by taking the fiber infimum of the joint objective along the output
projection. -/
lemma image_convex
    {m n : Nat} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (f : (Fin m → ℝ) → EReal)
    (hF_proper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_convex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) :
    is_convex_function (image F f) := by
  let liftedf : (Fin (n + m) → ℝ) → EReal :=
    fun z ↦ f (projLamLinearMap (n := n) (m := m) z)
  let liftedF : (Fin (n + m) → ℝ) → EReal :=
    fun z ↦
      F (projLamLinearMap (n := n) (m := m) z) (projXLinearMap (n := n) (m := m) z)
  have hliftedf_proper : IsProperExtendedRealFunction liftedf := by
    constructor
    · -- The lifted first summand inherits the exclusion of `⊥` from `f`.
      intro z
      simpa [liftedf] using hf_proper.ne_bot (projLamLinearMap (n := n) (m := m) z)
    · -- Any finite point of `f` extends to a finite point of the lifted function.
      rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0⟩
      refine ⟨Fin.append (0 : Fin n → ℝ) u0, ?_⟩
      change f (fun j ↦ Fin.append (0 : Fin n → ℝ) u0 (Fin.natAdd n j)) < ⊤
      simpa only [Fin.append_right] using (mem_effective_domain.mp hu0)
  have hliftedF_proper : IsProperExtendedRealFunction liftedF := by
    constructor
    · -- The lifted bifunction summand inherits the exclusion of `⊥` from the joint properness of
      -- `(u, x) ↦ F u x`.
      intro z
      simpa [liftedF] using
        hF_proper.ne_bot
          (projLamLinearMap (n := n) (m := m) z, projXLinearMap (n := n) (m := m) z)
    · -- A finite point of the product function becomes a finite point of the lifted function by
      -- packing `(x, u)` into the combined coordinates.
      rcases hF_proper.effective_domain_nonempty with ⟨p0, hp0⟩
      refine ⟨Fin.append p0.2 p0.1, ?_⟩
      change F (fun j ↦ Fin.append p0.2 p0.1 (Fin.natAdd n j))
        (fun i ↦ Fin.append p0.2 p0.1 (Fin.castAdd m i)) < ⊤
      simpa only [Fin.append_left, Fin.append_right] using (mem_effective_domain.mp hp0)
  have hliftedf_convex : is_convex_function liftedf := by
    -- Convexity of `f` survives the projection that forgets the `x`-coordinates.
    simpa [liftedf] using
      is_convex_function_precompose_linearMap
        (A := projLamLinearMap (n := n) (m := m)) (hg := hf_convex)
  have hliftedF_convex : is_convex_function liftedF := by
    let pairMap : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
      (projLamLinearMap (n := n) (m := m)).prod (projXLinearMap (n := n) (m := m))
    -- Joint convexity of `F` survives the linear reparameterization from combined coordinates to
    -- the pair `(u, x)`.
    simpa [liftedF, pairMap] using
      is_convex_function_precompose_linearMap
        (A := pairMap) (g := fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2)
        (hg := hF_convex)
  have hsumConv :
      ConvexFunctionOn (Set.univ : Set (Fin (n + m) → ℝ)) (fun z ↦ liftedf z + liftedF z) := by
    -- The combined objective is the sum of two proper convex functions on the product space.
    exact convexFunctionOn_add_of_proper
      (properConvexFunctionOn_univ_iff.mpr ⟨hliftedf_proper, hliftedf_convex⟩)
      (properConvexFunctionOn_univ_iff.mpr ⟨hliftedF_proper, hliftedF_convex⟩)
  have himageConv :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x ↦ sInf { z : EReal |
          ∃ y : Fin (n + m) → ℝ,
            projXLinearMap (n := n) (m := m) y = x ∧ z = liftedf y + liftedF y }) := by
    -- Theorem 5.7: fiber infima under a linear map preserve convexity.
    simpa using
      (convexFunctionOn_inf_fiber_linearMap (A := projXLinearMap (n := n) (m := m))
        (h := fun z ↦ liftedf z + liftedF z) hsumConv)
  have hEq :
      (fun x ↦ sInf { z : EReal |
          ∃ y : Fin (n + m) → ℝ,
            projXLinearMap (n := n) (m := m) y = x ∧ z = liftedf y + liftedF y }) =
        image F f := by
    funext x
    have hset :
        { z : EReal |
            ∃ y : Fin (n + m) → ℝ,
              projXLinearMap (n := n) (m := m) y = x ∧ z = liftedf y + liftedF y } =
          Set.range (fun u : Fin m → ℝ ↦ f u + F u x) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        -- Any point in the fiber is determined by its `u`-coordinates once the `x`-coordinates are
        -- fixed.
        refine ⟨projLamLinearMap (n := n) (m := m) y, ?_⟩
        simp [liftedf, liftedF, hy]
      · rintro ⟨u, rfl⟩
        -- Conversely, any `u` can be packed with the fixed `x` into a point of the projection
        -- fiber.
        refine ⟨Fin.append x u, ?_, ?_⟩
        · ext i
          simp [projXLinearMap]
        · change f u + F u x =
            f (fun j ↦ Fin.append x u (Fin.natAdd n j)) +
              F (fun j ↦ Fin.append x u (Fin.natAdd n j))
                (fun i ↦ Fin.append x u (Fin.castAdd m i))
          simp only [Fin.append_left, Fin.append_right]
    -- The Chapter 1 fiber-infimum formula is exactly the `iInf` defining `image`.
    rw [hset, sInf_range, image]
  have himageConv' : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (image F f) := by
    simpa [hEq] using himageConv
  -- Translate the Chapter 1 `ConvexFunctionOn` conclusion back to the local epigraph predicate.
  simpa [is_convex_function, ConvexFunctionOn, epigraph_univ_eq_realEpigraph, realEpigraph] using himageConv'


/-- The qualification point lifts to a common relative-interior point of the two packed
summands used in the Fenchel conjugate-of-a-sum argument. -/
private lemma packedSummands_common_ri
    {m n : Nat} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (f : (Fin m → ℝ) → EReal)
    (hF_proper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_convex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hf_convex : is_convex_function f)
    (hri :
      (intrinsicInterior ℝ (effective_domain f) ∩
          intrinsicInterior ℝ (bifunctionDom F)).Nonempty) :
    (intrinsicInterior ℝ
          (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ))
            (fun z ↦ f (fun i ↦ z (Fin.castAdd n i)))) ∩
        intrinsicInterior ℝ
          (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ))
            (bifunctionGraphFunction F))).Nonempty := by
  rcases hri with ⟨u, hu_f, hu_F⟩
  let pairMap : (Fin (m + n) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun z ↦
        (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j))
      map_add' := by
        intro z w
        ext i <;> simp
      map_smul' := by
        intro a z
        ext i <;> simp }
  have hPackedEReal : is_convex_function (bifunctionGraphFunction F) := by
    exact (is_convex_function_precompose_linearMap
        (A := pairMap)
        (g := fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2) hF_convex)
  let domF := effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ))
    (bifunctionGraphFunction F)
  let eGraph := EuclideanSpace.equiv (ι := Fin (m + n)) (𝕜 := ℝ)
  let eParam := EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)
  let A : EuclideanSpace ℝ (Fin (m + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    eParam.symm.toLinearMap.comp ((projXLinearMap (n := m) (m := n)).comp eGraph.toLinearMap)
  have hDomConv : Convex ℝ domF := by
    apply effectiveDomain_convex
    change Convex ℝ (epigraph Set.univ (bifunctionGraphFunction F))
    rwa [epigraph_univ_eq_realEpigraph]
  have hEuclideanConv : Convex ℝ (eGraph.symm '' domF) :=
    hDomConv.linear_image eGraph.symm.toLinearMap
  have hCoord (z : Fin (m + n) → ℝ) :
      A (eGraph.symm z) = eParam.symm (fun i ↦ z (Fin.castAdd n i)) := by
    change eParam.symm (projXLinearMap (eGraph (eGraph.symm z))) = _
    rw [eGraph.apply_symm_apply]
    rfl
  have hImage : A '' (eGraph.symm '' domF) = eParam.symm '' bifunctionDom F := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(fun i ↦ z (Fin.castAdd n i)), ?_, (hCoord z).symm⟩
      change z ∈ effectiveDomain Set.univ (bifunctionGraphFunction F) at hz
      rw [effectiveDomain_eq] at hz
      exact ⟨(fun j ↦ z (Fin.natAdd m j)), ne_of_lt hz.2⟩
    · rintro ⟨v, ⟨x, hx⟩, rfl⟩
      refine ⟨eGraph.symm (Fin.append v x), ⟨Fin.append v x, ?_, rfl⟩, ?_⟩
      · change Fin.append v x ∈ effectiveDomain Set.univ (bifunctionGraphFunction F)
        rw [effectiveDomain_eq]
        refine ⟨Set.mem_univ _, ?_⟩
        change F (fun i ↦ Fin.append v x (Fin.castAdd n i))
          (fun j ↦ Fin.append v x (Fin.natAdd m j)) < ⊤
        simpa only [Fin.append_left, Fin.append_right] using (lt_top_iff_ne_top.2 hx)
      · rw [hCoord]
        congr 1
        funext i
        exact Fin.append_left v x i
  have hu_e : eParam.symm u ∈ euclideanRelativeInterior m (A '' (eGraph.symm '' domF)) := by
    rw [hImage]
    apply (mem_euclideanRelativeInterior_fin_iff
      (n := m) (C := bifunctionDom F) (x := u)).1
    rwa [euclideanRelativeInterior_fin_eq_intrinsicInterior]
  obtain ⟨zE, hzE, hA⟩ :=
    relativeInterior_image_subset_image_relativeInterior (m + n) m
      (eGraph.symm '' domF) hEuclideanConv A hu_e
  let z := eGraph zE
  let x0 := fun j : Fin n ↦ z (Fin.natAdd m j)
  have hAppend : Fin.append u x0 = z := by
    have hzE' : eGraph.symm z = zE := eGraph.symm_apply_apply zE
    rw [← hzE', hCoord] at hA
    have hFront := eParam.symm.injective hA
    rw [← hFront]
    funext i
    cases i using Fin.addCases <;> simp [x0]
  have hxF' :
      Fin.append u x0 ∈ intrinsicInterior ℝ
        (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ))
          (bifunctionGraphFunction F)) := by
    rw [hAppend, ← euclideanRelativeInterior_fin_eq_intrinsicInterior]
    apply (mem_euclideanRelativeInterior_fin_iff (n := m + n) (C := domF) (x := z)).2
    change eGraph.symm (eGraph zE) ∈ euclideanRelativeInterior (m + n) (eGraph.symm '' domF)
    rw [eGraph.symm_apply_apply]
    exact hzE
  have hu_f_dom : u ∈ effective_domain f := intrinsicInterior_subset hu_f
  let liftedf : (Fin (m + n) → ℝ) → EReal :=
    fun z ↦ f (fun i ↦ z (Fin.castAdd n i))
  let projU : (Fin (m + n) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z i ↦ z (Fin.castAdd n i)
      map_add' := by intro z w; ext i; simp
      map_smul' := by intro a z; ext i; simp }
  have hlifted_conv : is_convex_function liftedf := by
    simpa [liftedf, projU] using
      (is_convex_function_precompose_linearMap
        (A := projU) (g := f) hf_convex)
  have hdom_conv :
      Convex ℝ (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf) :=
    effectiveDomain_convex
      (S := (Set.univ : Set (Fin (m + n) → ℝ)))
      (f := liftedf)
      (by
        change Convex ℝ (epigraph Set.univ liftedf)
        rw [epigraph_univ_eq_realEpigraph]
        exact hlifted_conv)
  let eMN := EuclideanSpace.equiv (ι := Fin (m + n)) (𝕜 := ℝ)
  let eM := EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)
  let eN := EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
  let C : Set (EuclideanSpace ℝ (Fin (m + n))) :=
    eMN.symm '' effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf
  have hC : Convex ℝ C := by
    simpa [C] using hdom_conv.linear_image eMN.symm.toLinearMap
  let append :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin (m + n)) :=
    fun y z ↦ eMN.symm (Fin.append (eM y) (eN z))
  let Cy : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ {z | append y z ∈ C}
  let D : Set (EuclideanSpace ℝ (Fin m)) := {y | (Cy y).Nonempty}
  have hD : D = eM.symm '' effective_domain f := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨eM y, ?_, by simp [eM]⟩
      have hz' :
          Fin.append (eM y) (eN z) ∈
            effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf := by
        simpa [D, Cy, append, C] using hz
      rw [effectiveDomain_eq] at hz'
      simpa [liftedf, effective_domain] using hz'.2
    · rintro ⟨u', hu', rfl⟩
      refine ⟨eN.symm 0, ?_⟩
      have hp :
          Fin.append u' (0 : Fin n → ℝ) ∈
            effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf := by
        rw [effectiveDomain_eq]
        refine ⟨Set.mem_univ _, ?_⟩
        simpa [liftedf, effective_domain] using hu'
      simpa [D, Cy, append, C] using hp
  have huD : eM.symm u ∈ euclideanRelativeInterior m D := by
    have huFin : u ∈ euclideanRelativeInterior_fin m (effective_domain f) := by
      rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
      exact hu_f
    have huImage :=
      (mem_euclideanRelativeInterior_fin_iff (n := m) (C := effective_domain f) (x := u)).1 huFin
    simpa [hD, eM] using huImage
  have hxCy : eN.symm x0 ∈ euclideanRelativeInterior n (Cy (eM.symm u)) := by
    have hCy : Cy (eM.symm u) = Set.univ := by
      ext z
      have hp :
          Fin.append u (eN z) ∈
            effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf := by
        rw [effectiveDomain_eq]
        refine ⟨Set.mem_univ _, ?_⟩
        simpa [liftedf, effective_domain] using hu_f_dom
      simpa [Cy, append, C] using hp
    rw [hCy]
    rw [show euclideanRelativeInterior n
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = Set.univ by
      simpa using
        (euclideanRelativeInterior_affineSubspace_eq n
          (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))]
    simp
  have hxC :
      append (eM.symm u) (eN.symm x0) ∈ euclideanRelativeInterior (m + n) C := by
    exact
      (euclideanRelativeInterior_mem_iff_relativeInterior_section m n C hC
        (eM.symm u) (eN.symm x0)).2 ⟨huD, hxCy⟩
  have hxLiftedFin :
      Fin.append u x0 ∈ euclideanRelativeInterior_fin (m + n)
        (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf) := by
    apply (mem_euclideanRelativeInterior_fin_iff
      (n := m + n)
      (C := effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf)
      (x := Fin.append u x0)).2
    simpa only [append, C, ContinuousLinearEquiv.apply_symm_apply] using hxC
  have hxLifted :
      Fin.append u x0 ∈ intrinsicInterior ℝ
        (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf) := by
    rw [← euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact hxLiftedFin
  change Fin.append u x0 ∈ intrinsicInterior ℝ
    (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ))
      (fun z ↦ f (fun i ↦ z (Fin.castAdd n i)))) at hxLifted
  exact ⟨Fin.append u x0, hxLifted, hxF'⟩

/-- Conjugating the graph packed as `(x,u)` at `(xStar,-uStar)` gives the signed inverse
adjoint. -/
private lemma conjugate_swappedGraph
    {m n : Nat} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (uStar : Fin m → ℝ) (xStar : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (fun z : Fin (n + m) → ℝ ↦
          F (fun i ↦ z (Fin.natAdd n i)) (fun j ↦ z (Fin.castAdd m j)))
        (Fin.append xStar (-uStar)) =
      inverseAdjoint F uStar xStar := by
  rw [inverseAdjoint]
  simp only [fenchelConjugate_eq_iSup]
  apply le_antisymm
  · refine iSup_le ?_
    intro z
    let x : Fin n → ℝ := fun j ↦ z (Fin.castAdd m j)
    let u : Fin m → ℝ := fun i ↦ z (Fin.natAdd n i)
    have hz : z = Fin.append x u := by
      ext i
      cases i using Fin.addCases <;> simp [x, u]
    calc
      (((dotProduct z (Fin.append xStar (-uStar)) : ℝ) : EReal) - F u x) =
          (((dotProduct (Fin.append u x) ((Fin.append (-uStar) xStar)) : ℝ) :
              EReal) - bifunctionGraphFunction F (Fin.append u x)) := by
            rw [hz]
            simp [dotProduct_finAppend,
              bifunctionGraphFunction, x, u, dotProduct_neg, add_comm]
      _ ≤ ⨆ w : Fin (m + n) → ℝ,
          (((dotProduct w ((Fin.append (-uStar) xStar)) : ℝ) : EReal) -
            bifunctionGraphFunction F w) :=
        le_iSup (fun w : Fin (m + n) → ℝ ↦
          (((dotProduct w ((Fin.append (-uStar) xStar)) : ℝ) : EReal) -
            bifunctionGraphFunction F w)) (Fin.append u x)
  · refine iSup_le ?_
    intro w
    let u : Fin m → ℝ := fun i ↦ w (Fin.castAdd n i)
    let x : Fin n → ℝ := fun j ↦ w (Fin.natAdd m j)
    have hw : w = Fin.append u x := by
      ext i
      cases i using Fin.addCases <;> simp [u, x]
    calc
      (((dotProduct w ((Fin.append (-uStar) xStar)) : ℝ) : EReal) -
          bifunctionGraphFunction F w) =
          (((dotProduct (Fin.append x u) (Fin.append xStar (-uStar)) : ℝ) : EReal) -
            F u x) := by
              rw [hw]
              simp [dotProduct_finAppend,
                bifunctionGraphFunction, u, x, dotProduct_neg, add_comm]
      _ ≤ ⨆ z : Fin (n + m) → ℝ,
          (((dotProduct z (Fin.append xStar (-uStar)) : ℝ) : EReal) -
            F (fun i ↦ z (Fin.natAdd n i)) (fun j ↦ z (Fin.castAdd m j))) :=
        by
          simpa using
            (le_iSup (fun z : Fin (n + m) → ℝ ↦
              (((dotProduct z (Fin.append xStar (-uStar)) : ℝ) : EReal) -
                F (fun i ↦ z (Fin.natAdd n i)) (fun j ↦ z (Fin.castAdd m j))))
              (Fin.append x u))

/-- The conjugate of the cylindrical lift `(x,u) ↦ f u` is `⊤` when the first
dual block is nonzero and equals the conjugate of `f` on the zero block. -/
private lemma conjugate_liftSnd
    {m n : Nat} (f : (Fin m → ℝ) → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ERealConvex.fenchelConjugate (fun z : Fin (n + m) → ℝ ↦ f (fun i ↦ z (Fin.natAdd n i)))
        (Fin.append a b) =
      if a = 0 then ERealConvex.fenchelConjugate f b else ⊤ := by
  by_cases ha : a = 0
  · subst a
    rw [ite_eq_left rfl]
    simp only [fenchelConjugate_eq_iSup]
    apply le_antisymm
    · refine iSup_le ?_
      intro z
      let x : Fin n → ℝ := fun j ↦ z (Fin.castAdd m j)
      let u : Fin m → ℝ := fun i ↦ z (Fin.natAdd n i)
      have hz : z = Fin.append x u := by
        ext i
        cases i using Fin.addCases <;> simp [x, u]
      calc
        (((dotProduct z (Fin.append (0 : Fin n → ℝ) b) : ℝ) : EReal) - f u) =
            (((dotProduct u b : ℝ) : EReal) - f u) := by
              rw [hz, dotProduct_finAppend]
              simp
        _ ≤ ⨆ v : Fin m → ℝ, (((dotProduct v b : ℝ) : EReal) - f v) :=
          le_iSup (fun v : Fin m → ℝ ↦ (((dotProduct v b : ℝ) : EReal) - f v)) u
    · refine iSup_le ?_
      intro u
      have hle := le_iSup
        (fun z : Fin (n + m) → ℝ ↦
          (((dotProduct z (Fin.append (0 : Fin n → ℝ) b) : ℝ) : EReal) -
            f (fun i ↦ z (Fin.natAdd n i))))
        (Fin.append (0 : Fin n → ℝ) u)
      simpa [dotProduct_finAppend] using hle
  · rw [ite_eq_right ha]
    simp only [fenchelConjugate_eq_iSup, EReal.eq_top_iff_forall_lt]
    rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_top⟩
    have hu0_bot : f u0 ≠ (⊥ : EReal) := hf_proper.ne_bot u0
    change f u0 < ⊤ at hu0_top
    cases hfu : f u0 with
    | bot => exact (hu0_bot hfu).elim
    | top => exact ((ne_of_lt hu0_top) hfu).elim
    | coe r =>
      intro y
      have hq : 0 < dotProduct a a := dotProduct_self_pos_of_ne_zero ha
      let q : ℝ := dotProduct a a
      let t : ℝ := (y + r - dotProduct u0 b + 1) / q
      let z : Fin (n + m) → ℝ := Fin.append (t • a) u0
      have hscale : dotProduct (t • a) a = t * q := by
        simpa [q, smul_eq_mul] using (smul_dotProduct t a a)
      have hdot : dotProduct z (Fin.append a b) = y + r + 1 := by
        rw [show z = Fin.append (t • a) u0 by rfl,
          dotProduct_finAppend, hscale]
        dsimp [t, q]
        field_simp [ne_of_gt hq]
        ring
      have hterm :
          ((((y + 1 : ℝ) : EReal))) =
            (((dotProduct z (Fin.append a b) : ℝ) : EReal) -
              f (fun i ↦ z (Fin.natAdd n i))) := by
        symm
        calc
          (((dotProduct z (Fin.append a b) : ℝ) : EReal) -
              f (fun i ↦ z (Fin.natAdd n i))) =
              (((y + r + 1 : ℝ) : EReal) - (r : EReal)) := by
                simp [z, hfu, hdot]
          _ = ((((y + r + 1) - r : ℝ) : EReal)) := by
            rw [EReal.coe_sub]
          _ = (((y + 1 : ℝ) : EReal)) := by
            congr 1
            ring
      have hlt : ((y : ℝ) : EReal) < (((y + 1 : ℝ) : EReal)) := by
        exact_mod_cast (show y < y + 1 by linarith)
      exact lt_of_lt_of_le hlt (by
        rw [hterm]
        exact le_iSup
          (fun z : Fin (n + m) → ℝ ↦
            (((dotProduct z (Fin.append a b) : ℝ) : EReal) -
              f (fun i ↦ z (Fin.natAdd n i)))) z)

/-- The conjugate of the cylindrical lift `(u,x) ↦ f u` is the conjugate of `f` when the
second dual block is zero and is `⊤` otherwise. -/
private lemma conjugate_liftFst
    {m n : Nat} (f : (Fin m → ℝ) → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (b : Fin m → ℝ) (a : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (fun z : Fin (m + n) → ℝ ↦ f (fun i ↦ z (Fin.castAdd n i)))
        (Fin.append b a) =
      if a = 0 then ERealConvex.fenchelConjugate f b else ⊤ := by
  by_cases ha : a = 0
  · subst a
    rw [ite_eq_left rfl]
    simp only [fenchelConjugate_eq_iSup]
    apply le_antisymm
    · refine iSup_le ?_
      intro z
      let u : Fin m → ℝ := fun i ↦ z (Fin.castAdd n i)
      let x : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
      have hz : z = Fin.append u x := by
        ext i
        cases i using Fin.addCases <;> simp [u, x]
      calc
        (((dotProduct z (Fin.append b (0 : Fin n → ℝ)) : ℝ) : EReal) - f u) =
            (((dotProduct u b : ℝ) : EReal) - f u) := by
              rw [hz, dotProduct_finAppend]
              simp
        _ ≤ ⨆ v : Fin m → ℝ, (((dotProduct v b : ℝ) : EReal) - f v) :=
          le_iSup (fun v : Fin m → ℝ ↦ (((dotProduct v b : ℝ) : EReal) - f v)) u
    · refine iSup_le ?_
      intro u
      have hle := le_iSup
        (fun z : Fin (m + n) → ℝ ↦
          (((dotProduct z (Fin.append b (0 : Fin n → ℝ)) : ℝ) : EReal) -
            f (fun i ↦ z (Fin.castAdd n i))))
        (Fin.append u (0 : Fin n → ℝ))
      simpa [dotProduct_finAppend] using hle
  · rw [ite_eq_right ha]
    simp only [fenchelConjugate_eq_iSup, EReal.eq_top_iff_forall_lt]
    rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_top⟩
    have hu0_bot : f u0 ≠ (⊥ : EReal) := hf_proper.ne_bot u0
    change f u0 < ⊤ at hu0_top
    cases hfu : f u0 with
    | bot => exact (hu0_bot hfu).elim
    | top => exact ((ne_of_lt hu0_top) hfu).elim
    | coe r =>
      intro y
      have hq : 0 < dotProduct a a := dotProduct_self_pos_of_ne_zero ha
      let q : ℝ := dotProduct a a
      let t : ℝ := (y + r - dotProduct u0 b + 1) / q
      let z : Fin (m + n) → ℝ := Fin.append u0 (t • a)
      have hscale : dotProduct (t • a) a = t * q := by
        simpa [q, smul_eq_mul] using (smul_dotProduct t a a)
      have hdot : dotProduct z (Fin.append b a) = y + r + 1 := by
        rw [show z = Fin.append u0 (t • a) by rfl,
          dotProduct_finAppend, hscale]
        dsimp [t, q]
        field_simp [ne_of_gt hq]
        ring
      have hterm :
          ((((y + 1 : ℝ) : EReal))) =
            (((dotProduct z (Fin.append b a) : ℝ) : EReal) -
              f (fun i ↦ z (Fin.castAdd n i))) := by
        symm
        calc
          (((dotProduct z (Fin.append b a) : ℝ) : EReal) -
              f (fun i ↦ z (Fin.castAdd n i))) =
              (((y + r + 1 : ℝ) : EReal) - (r : EReal)) := by
                simp [z, hfu, hdot]
          _ = ((((y + r + 1) - r : ℝ) : EReal)) := by rw [EReal.coe_sub]
          _ = (((y + 1 : ℝ) : EReal)) := by congr 1 <;> ring
      have hlt : ((y : ℝ) : EReal) < (((y + 1 : ℝ) : EReal)) := by
        exact_mod_cast (show y < y + 1 by linarith)
      exact lt_of_lt_of_le hlt (by
        rw [hterm]
        exact le_iSup
          (fun z : Fin (m + n) → ℝ ↦
            (((dotProduct z (Fin.append b a) : ℝ) : EReal) -
              f (fun i ↦ z (Fin.castAdd n i)))) z)

/-- Conjugating the partial infimum is the same as conjugating the packed joint objective at
the dual vector whose parameter block is zero. -/
private lemma conjugate_image_eq_packed
    {m n : Nat} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (f : (Fin m → ℝ) → EReal) (xStar : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (image F f) xStar =
      ERealConvex.fenchelConjugate (fun z : Fin (m + n) → ℝ ↦
          f (fun i ↦ z (Fin.castAdd n i)) +
            bifunctionGraphFunction F z)
        (Fin.append (0 : Fin m → ℝ) xStar) := by
  have hsub (x : Fin n → ℝ) :
      (((dotProduct x xStar : ℝ) : EReal) - image F f x) =
        ⨆ u : Fin m → ℝ,
          (((dotProduct x xStar : ℝ) : EReal) - (f u + F u x)) := by
    rw [image]
    exact erealReal_sub_iInf_eq_iSup_sub (dotProduct x xStar) (fun u ↦ f u + F u x)
  simp only [fenchelConjugate_eq_iSup]
  apply le_antisymm
  · refine iSup_le ?_
    intro x
    rw [hsub]
    refine iSup_le ?_
    intro u
    have hle := le_iSup
      (fun z : Fin (m + n) → ℝ ↦
        (((dotProduct z (Fin.append (0 : Fin m → ℝ) xStar) : ℝ) : EReal) -
          (f (fun i ↦ z (Fin.castAdd n i)) + bifunctionGraphFunction F z)))
      (Fin.append u x)
    simpa [dotProduct_finAppend, bifunctionGraphFunction] using hle
  · refine iSup_le ?_
    intro z
    let u : Fin m → ℝ := fun i ↦ z (Fin.castAdd n i)
    let x : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
    have hz : z = Fin.append u x := by
      ext i
      cases i using Fin.addCases <;> simp [u, x]
    calc
      (((dotProduct z (Fin.append (0 : Fin m → ℝ) xStar) : ℝ) : EReal) -
          (f u + bifunctionGraphFunction F z)) =
          (((dotProduct x xStar : ℝ) : EReal) - (f u + F u x)) := by
            rw [hz, dotProduct_finAppend]
            simp [bifunctionGraphFunction, u, x]
      _ ≤ ⨆ v : Fin m → ℝ,
          (((dotProduct x xStar : ℝ) : EReal) - (f v + F v x)) :=
        le_iSup (fun v : Fin m → ℝ ↦
          (((dotProduct x xStar : ℝ) : EReal) - (f v + F v x))) u
      _ = (((dotProduct x xStar : ℝ) : EReal) - image F f x) := hsub x |>.symm
      _ ≤ ⨆ y : Fin n → ℝ,
          (((dotProduct y xStar : ℝ) : EReal) - image F f y) :=
        le_iSup (fun y : Fin n → ℝ ↦
          (((dotProduct y xStar : ℝ) : EReal) - image F f y)) x

/-- The weighted image of a jointly proper convex kernel and a proper convex weight is
convex. If the intrinsic interiors of the weight's effective domain and the kernel's
parameter domain meet, the conjugate equals the image of the conjugate weight under the
signed inverse adjoint. The dual infimum is attained at every output dual vector. -/
theorem image_convex_and_conjugate
    {m n : Nat} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (f : (Fin m → ℝ) → EReal)
    (hF_proper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_convex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) :
    is_convex_function (image F f) ∧
      ( (intrinsicInterior ℝ (effective_domain f) ∩ intrinsicInterior ℝ (bifunctionDom F)).Nonempty →
        ERealConvex.fenchelConjugate (image F f) =
          image (inverseAdjoint F) (ERealConvex.fenchelConjugate f) ∧
        (∀ xStar : Fin n → ℝ,
          ∃ uStar : Fin m → ℝ,
            image (inverseAdjoint F) (ERealConvex.fenchelConjugate f)
                xStar =
              ERealConvex.fenchelConjugate f uStar +
                (inverseAdjoint F) uStar xStar) ) :=
  by
    refine ⟨?_, ?_⟩
    · -- First discharge the convexity half by rewriting `Ff` as a fiber infimum of a convex
      -- function on the product space and applying Theorem 5.7.
      exact image_convex F f hF_proper hF_convex hf_proper hf_convex
    · intro hri
      let liftedf : (Fin (m + n) → ℝ) → EReal :=
        fun z ↦ f (fun i ↦ z (Fin.castAdd n i))
      let liftedF : (Fin (m + n) → ℝ) → EReal := bifunctionGraphFunction F
      let projU : (Fin (m + n) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun z i ↦ z (Fin.castAdd n i)
          map_add' := by intro z w; ext i; simp
          map_smul' := by intro a z; ext i; simp }
      have hliftedf_proper : IsProperExtendedRealFunction liftedf := by
        constructor
        · intro z
          exact hf_proper.ne_bot (fun i ↦ z (Fin.castAdd n i))
        · rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0⟩
          exact ⟨Fin.append u0 (0 : Fin n → ℝ), by simpa [liftedf]⟩
      have hliftedF_proper : IsProperExtendedRealFunction liftedF := by
        constructor
        · intro z
          exact hF_proper.ne_bot
            (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j))
        · rcases hF_proper.effective_domain_nonempty with ⟨p0, hp0⟩
          exact ⟨Fin.append p0.1 p0.2, by simpa [liftedF, bifunctionGraphFunction]⟩
      have hliftedf_convex : is_convex_function liftedf := by
        simpa [liftedf, projU] using
          (is_convex_function_precompose_linearMap
            (A := projU) (g := f) hf_convex)
      let pairMap :
          (Fin (m + n) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
        { toFun := fun z ↦
            (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j))
          map_add' := by intro z w; ext i <;> simp
          map_smul' := by intro a z; ext i <;> simp }
      have hliftedF_convex : is_convex_function liftedF := by
        exact (is_convex_function_precompose_linearMap
            (A := pairMap)
            (g := fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2) hF_convex)
      have hliftedf_pc :
          ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) liftedf :=
        properConvexFunctionOn_univ_iff.mpr ⟨hliftedf_proper, hliftedf_convex⟩
      have hliftedF_pc :
          ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) liftedF :=
        properConvexFunctionOn_univ_iff.mpr ⟨hliftedF_proper, hliftedF_convex⟩
      have hriPacked :
          (intrinsicInterior ℝ
                (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedf) ∩
              intrinsicInterior ℝ
                (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) liftedF)).Nonempty := by
        simpa [liftedf, liftedF] using
          packedSummands_common_ri
            F f hF_proper hF_convex hf_convex hri
      have hriEuclidean :
          (euclideanRelativeInterior (m + n)
              ((fun x : EuclideanSpace ℝ (Fin (m + n)) ↦ (x : Fin (m + n) → ℝ)) ⁻¹'
                effectiveDomain Set.univ liftedf) ∩
            euclideanRelativeInterior (m + n)
              ((fun x : EuclideanSpace ℝ (Fin (m + n)) ↦ (x : Fin (m + n) → ℝ)) ⁻¹'
                effectiveDomain Set.univ liftedF)).Nonempty := by
        obtain ⟨z, hzf, hzF⟩ := hriPacked
        let e := EuclideanSpace.equiv (ι := Fin (m + n)) (𝕜 := ℝ)
        have hPreimage (C : Set (Fin (m + n) → ℝ)) :
            ((fun x : EuclideanSpace ℝ (Fin (m + n)) ↦ (x : Fin (m + n) → ℝ)) ⁻¹' C) =
              e.symm '' C := by
          ext y
          constructor
          · intro hy
            exact ⟨e y, hy, e.symm_apply_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            change e (e.symm x) ∈ C
            rwa [e.apply_symm_apply]
        refine ⟨e.symm z, ?_, ?_⟩
        · rw [hPreimage]
          exact (mem_euclideanRelativeInterior_fin_iff (n := m + n)
            (C := effectiveDomain Set.univ liftedf) (x := z)).1
            (by rwa [euclideanRelativeInterior_fin_eq_intrinsicInterior])
        · rw [hPreimage]
          exact (mem_euclideanRelativeInterior_fin_iff (n := m + n)
            (C := effectiveDomain Set.univ liftedF) (x := z)).1
            (by rwa [euclideanRelativeInterior_fin_eq_intrinsicInterior])
      have hSec := ERealConvex.conjugate_add_eq_infConv_of_common_ri
        liftedf liftedF hliftedf_pc hliftedF_pc hriEuclidean
      have hSecEq := hSec.1
      have hliftedF_conj_ne_bot :
          ∀ zStar : Fin (m + n) → ℝ,
            ERealConvex.fenchelConjugate liftedF zStar ≠ (⊥ : EReal) := by
        intro zStar
        apply fenchelConjugate_ne_bot_of_exists_ne_top (m + n) liftedF
        obtain ⟨z, hz⟩ := hliftedF_proper.effective_domain_nonempty
        exact ⟨z, ne_of_lt (mem_effective_domain.mp hz)⟩
      have hInfEq (xStar : Fin n → ℝ) :
          infimal_convolution (ERealConvex.fenchelConjugate liftedf)
              (ERealConvex.fenchelConjugate liftedF)
              (Fin.append (0 : Fin m → ℝ) xStar) =
            image (inverseAdjoint F) (ERealConvex.fenchelConjugate f) xStar := by
        let a := ERealConvex.fenchelConjugate liftedf
        let b := ERealConvex.fenchelConjugate liftedF
        let x := Fin.append (0 : Fin m → ℝ) xStar
        have heq : infimal_convolution a b x = ⨅ z, b z + a (x - z) := by
          calc
            _ = sInf {r | ∃ z, r = b z + a (x - z)} := infimal_convolution_eq_sInf_param a b x
            _ = sInf (Set.range (fun z ↦ b z + a (x - z))) := by
              congr 1
              ext r
              simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
            _ = _ := sInf_range
        rw [heq, image]
        dsimp only [a, b, x]
        apply le_antisymm
        · refine le_iInf ?_
          intro uStar
          have hle := iInf_le
            (fun z : Fin (m + n) → ℝ ↦
              ERealConvex.fenchelConjugate liftedF z +
                ERealConvex.fenchelConjugate liftedf
                  (Fin.append (0 : Fin m → ℝ) xStar - z))
            (Fin.append (-uStar) xStar)
          have hdiff0 :
              Fin.append (0 : Fin m → ℝ) xStar - Fin.append (-uStar) xStar =
                Fin.append uStar (0 : Fin n → ℝ) := by
            ext i
            cases i using Fin.addCases <;> simp
          calc
            _ ≤ ERealConvex.fenchelConjugate liftedF (Fin.append (-uStar) xStar) +
                ERealConvex.fenchelConjugate liftedf
                  (Fin.append (0 : Fin m → ℝ) xStar - Fin.append (-uStar) xStar) := hle
            _ = ERealConvex.fenchelConjugate f uStar +
                inverseAdjoint F uStar xStar := by
              rw [hdiff0,
                conjugate_liftFst f hf_proper,
                ite_eq_left rfl]
              simp [liftedF, inverseAdjoint,
                add_comm]
        · refine le_iInf ?_
          intro z
          let c : Fin m → ℝ := fun i ↦ z (Fin.castAdd n i)
          let d : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
          have hz : z = Fin.append c d := by
            ext i
            cases i using Fin.addCases <;> simp [c, d]
          have hdiff :
              Fin.append (0 : Fin m → ℝ) xStar - z =
                Fin.append (-c) (xStar - d) := by
            rw [hz]
            ext i
            cases i using Fin.addCases <;> simp
          have hdiff' :
              Fin.append (0 : Fin m → ℝ) xStar - Fin.append c d =
                Fin.append (-c) (xStar - d) := by
            simpa [hz] using hdiff
          by_cases hd : xStar - d = 0
          · have hd' : d = xStar := by
              exact sub_eq_zero.mp hd |>.symm
            have hle := iInf_le
              (fun uStar : Fin m → ℝ ↦
                ERealConvex.fenchelConjugate f uStar + inverseAdjoint F uStar xStar) (-c)
            calc
              _ ≤ ERealConvex.fenchelConjugate f (-c) +
                  inverseAdjoint F (-c) xStar := hle
              _ = ERealConvex.fenchelConjugate liftedF z +
                  ERealConvex.fenchelConjugate liftedf
                    (Fin.append (0 : Fin m → ℝ) xStar - z) := by
                rw [hz, hdiff', hd,
                  conjugate_liftFst f hf_proper,
                  ite_eq_left rfl]
                simp [liftedF, inverseAdjoint,
                  hd', add_comm]
          · rw [hdiff, conjugate_liftFst f hf_proper,
              ite_eq_right hd]
            simp [hliftedF_conj_ne_bot z]
      have hConjEq :
          ERealConvex.fenchelConjugate (image F f) =
            image (inverseAdjoint F) (ERealConvex.fenchelConjugate f) := by
        funext xStar
        calc
          ERealConvex.fenchelConjugate (image F f) xStar =
              ERealConvex.fenchelConjugate (fun z ↦ liftedf z + liftedF z)
                (Fin.append (0 : Fin m → ℝ) xStar) := by
            simpa [liftedf, liftedF] using
              conjugate_image_eq_packed F f xStar
          _ = infimal_convolution (ERealConvex.fenchelConjugate liftedf)
                (ERealConvex.fenchelConjugate liftedF)
                (Fin.append (0 : Fin m → ℝ) xStar) :=
            congrFun hSecEq (Fin.append (0 : Fin m → ℝ) xStar)
          _ = image (inverseAdjoint F) (ERealConvex.fenchelConjugate f)
                xStar := hInfEq xStar
      refine ⟨hConjEq, ?_⟩
      intro xStar
      let target : Fin (m + n) → ℝ := Fin.append (0 : Fin m → ℝ) xStar
      let D := infimal_convolution (ERealConvex.fenchelConjugate liftedf)
        (ERealConvex.fenchelConjugate liftedF) target
      have hDdual : D = image (inverseAdjoint F) (ERealConvex.fenchelConjugate f) xStar :=
        hInfEq xStar
      rcases hSec.2 target with hDtop | ⟨z, hz⟩
      · change D = ⊤ at hDtop
        refine ⟨0, ?_⟩
        have hle := iInf_le
          (fun uStar : Fin m → ℝ ↦
            ERealConvex.fenchelConjugate f uStar + inverseAdjoint F uStar xStar) 0
        change image (inverseAdjoint F) (ERealConvex.fenchelConjugate f) xStar ≤ _ at hle
        rw [← hDdual, hDtop] at hle
        rw [← hDdual, hDtop, top_unique hle]
      · change D = _ at hz
        by_cases hDtop : D = ⊤
        · refine ⟨0, ?_⟩
          have hle := iInf_le
            (fun uStar : Fin m → ℝ ↦
              ERealConvex.fenchelConjugate f uStar + inverseAdjoint F uStar xStar) 0
          change image (inverseAdjoint F) (ERealConvex.fenchelConjugate f) xStar ≤ _ at hle
          rw [← hDdual, hDtop] at hle
          rw [← hDdual, hDtop, top_unique hle]
        · let c : Fin m → ℝ := fun i ↦ z (Fin.castAdd n i)
          let d : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
          have hzPack : z = Fin.append c d := by
            ext i
            cases i using Fin.addCases <;> simp [c, d]
          have hdiff : target - z = Fin.append (-c) (xStar - d) := by
            rw [hzPack]
            ext i
            cases i using Fin.addCases <;> simp [target]
          have hd : xStar - d = 0 := by
            by_contra hd
            rw [hdiff, conjugate_liftFst f hf_proper, ite_eq_right hd] at hz
            exact hDtop (by simpa [hliftedF_conj_ne_bot z] using hz)
          have hd' : d = xStar := (sub_eq_zero.mp hd).symm
          refine ⟨-c, ?_⟩
          rw [← hDdual, hz, hdiff, hd, conjugate_liftFst f hf_proper, ite_eq_left rfl]
          simp [hzPack, hd', liftedF, inverseAdjoint]

/-- For a jointly lower semicontinuous proper convex kernel and a lower semicontinuous
proper convex weight, a common intrinsic-interior point of the dual domains ensures that
the primal image is lower semicontinuous and attains its defining infimum everywhere.
Its conjugate equals the lower semicontinuous closure of the dual image. -/
theorem image_closed_attained_and_conjugate_eq_closure
    {m n : Nat} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (f : (Fin m → ℝ) → EReal)
    (hF_closed : LowerSemicontinuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_proper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hF_convex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2))
    (hf_closed : LowerSemicontinuous f) (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (hri :
      (intrinsicInterior ℝ (effective_domain (ERealConvex.fenchelConjugate f)) ∩
          intrinsicInterior ℝ (bifunctionDom (inverseAdjoint F))).Nonempty) :
    LowerSemicontinuous (image F f) ∧
      (∀ x : (Fin n → ℝ), ∃ u : (Fin m → ℝ), image F f x = f u + F u x) ∧
      ERealConvex.fenchelConjugate (image F f) =
        ERealFunction.lowerSemicontinuousClosure
          (image (inverseAdjoint F) (ERealConvex.fenchelConjugate f)) := by
  let G := inverseAdjoint F
  let fStar := ERealConvex.fenchelConjugate f
  let graphF := bifunctionGraphFunction F
  have hgraphFProper : IsProperExtendedRealFunction graphF := by
    refine ⟨?_, ?_⟩
    · intro z
      exact hF_proper.ne_bot
        ((fun i ↦ z (Fin.castAdd n i)), (fun j ↦ z (Fin.natAdd m j)))
    · rcases hF_proper.effective_domain_nonempty with ⟨p, hp⟩
      exact ⟨Fin.append p.1 p.2, by simpa [graphF, bifunctionGraphFunction]⟩
  let pairMap :
      (Fin (m + n) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun z ↦
        ((fun i ↦ z (Fin.castAdd n i)), (fun j ↦ z (Fin.natAdd m j)))
      map_add' := by intro z w; ext i <;> simp
      map_smul' := by intro a z; ext i <;> simp }
  have hgraphFConvex : is_convex_function graphF := by
    exact (is_convex_function_precompose_linearMap
        (A := pairMap)
        (g := fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2) hF_convex)
  have hgraphFPC : ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) graphF :=
    properConvexFunctionOn_univ_iff.mpr ⟨hgraphFProper, hgraphFConvex⟩
  have hconjPC :
      ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (ERealConvex.fenchelConjugate graphF) :=
    proper_fenchelConjugate_of_proper (m + n) hgraphFPC
  have hconjProper : IsProperExtendedRealFunction (ERealConvex.fenchelConjugate graphF) :=
    hconjPC.isProperExtendedRealFunction
  have hconjConvex : is_convex_function (ERealConvex.fenchelConjugate graphF) := by
    have hc := (fenchelConjugate_closedConvex (m + n) graphF).2
    change Convex ℝ (realEpigraph (ERealConvex.fenchelConjugate graphF))
    simpa only [ConvexFunction, ConvexFunctionOn, epigraph_univ_eq_realEpigraph] using hc
  let signedPairMap :
      ((Fin m → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin (m + n) → ℝ) :=
    { toFun := fun p ↦ Fin.append (-p.1) p.2
      map_add' := by intro p q; ext i; cases i using Fin.addCases <;> simp [add_comm]
      map_smul' := by intro a p; ext i; cases i using Fin.addCases <;> simp }
  have hGConvex : is_convex_function (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) := by
    simpa [G, graphF, signedPairMap, inverseAdjoint] using
      (is_convex_function_precompose_linearMap
        (A := signedPairMap) hconjConvex)
  have hGProper : IsProperExtendedRealFunction (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) := by
    constructor
    · intro p
      exact hconjProper.ne_bot (signedPairMap p)
    · rcases hconjProper.effective_domain_nonempty with ⟨z, hz⟩
      let u : Fin m → ℝ := fun i ↦ -z (Fin.castAdd n i)
      let x : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
      refine ⟨(u, x), ?_⟩
      have hpack : signedPairMap (u, x) = z := by
        ext i
        cases i using Fin.addCases <;> simp [signedPairMap, u, x]
      change ERealConvex.fenchelConjugate graphF (signedPairMap (u, x)) < ⊤
      rw [hpack]
      exact hz
  have hfPC : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) f :=
    properConvexFunctionOn_univ_iff.mpr ⟨hf_proper, hf_convex⟩
  have hfStarPC : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) fStar := by
    simpa [fStar] using proper_fenchelConjugate_of_proper m hfPC
  have hfStarProper : IsProperExtendedRealFunction fStar :=
    hfStarPC.isProperExtendedRealFunction
  have hfStarConvex : is_convex_function fStar := by
    have hc := (fenchelConjugate_closedConvex m f).2
    change Convex ℝ (realEpigraph fStar)
    simpa only [ConvexFunction, ConvexFunctionOn, epigraph_univ_eq_realEpigraph] using hc
  have hDual := image_convex_and_conjugate G fStar
    hGProper hGConvex hfStarProper hfStarConvex
  have hDualQualified := hDual.2 (by simpa [G, fStar] using hri)
  have hfBiconj : ERealConvex.fenchelConjugate fStar = f := by
    simpa [fStar] using
      fenchelConjugate_biconjugate_eq_of_closedConvex m f hf_closed
        (by
          change Convex ℝ (epigraph Set.univ f)
          rwa [epigraph_univ_eq_realEpigraph]) hf_proper.ne_bot
  have hGBiadj : inverseAdjoint G = F := by
    simpa [G] using
      inverseAdjoint_involutive F hF_closed hF_proper hF_convex
  let dualImage := image G fStar
  have hPrimalEq : ERealConvex.fenchelConjugate dualImage = image F f := by
    calc
      ERealConvex.fenchelConjugate dualImage =
          image (inverseAdjoint G)
            (ERealConvex.fenchelConjugate fStar) := by
              simpa [dualImage] using hDualQualified.1
      _ = image F f := by rw [hGBiadj, hfBiconj]
  have hDualConvex : ConvexFunction dualImage := by
    change Convex ℝ (epigraph Set.univ dualImage)
    rw [epigraph_univ_eq_realEpigraph]
    exact hDual.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hPrimalEq]
    exact (fenchelConjugate_closedConvex n dualImage).1
  · intro x
    rcases hDualQualified.2 x with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    simpa [hGBiadj, hfBiconj] using hu
  · rw [← hPrimalEq]
    calc
      ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate dualImage) =
          convexFunctionClosure dualImage :=
        ERealConvex.biconjugate_eq_convexFunctionClosure hDualConvex
      _ = ERealFunction.lowerSemicontinuousClosure dualImage :=
        convexFunctionClosure_eq_lowerSemicontinuousClosure dualImage
      _ = ERealFunction.lowerSemicontinuousClosure
          (image (inverseAdjoint F)
            (ERealConvex.fenchelConjugate f)) := by rfl

end Bifunction
