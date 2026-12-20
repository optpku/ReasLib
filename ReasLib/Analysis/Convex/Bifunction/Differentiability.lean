/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivative
public import ReasLib.Analysis.Convex.Bifunction.Subdifferential
public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Analysis.Calculus.Gradient.Coordinate
public import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.Ray
import ReasLib.Analysis.Normed.CoordinateDual
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.AppendCoordinates
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-!
# Differentiability of concave-convex bifunctions

For an extended-real-valued kernel that is concave in its first argument and convex
in its second, `Bifunction.packedKernel` concatenates the two coordinate blocks.
Directional difference quotients of the packed map agree with the mixed quotients
of the kernel. Joint differentiability identifies the two blocks of the gradient
of its real representative as the unique first-slice supergradient and
second-slice subgradient.

At a finite base point, singleton supporting sets give differentiability of the
reflected first slice and the second slice. The corresponding supporting vectors
represent the one-sided directional derivatives along each coordinate block by
dot products. Both central slices are finite on open convex neighborhoods, which
gives a common positive step bound for finiteness along either sign of a direction
in each block.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology Pointwise

namespace Bifunction

/-- A kernel on two coordinate blocks, viewed as a function of their concatenated coordinates. -/
def packedKernel {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin (m + n) → ℝ) → EReal :=
  fun z => K (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j))

/-- Packing recovers the kernel value on a concatenation of coordinates. -/
@[simp] theorem packedKernel_append {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    packedKernel K (Fin.append u v) = K u v := by
  simp [packedKernel]

/-- The two coordinate blocks of the gradient of the real representative of the packed kernel. -/
def packedGradientAt {m n : ℕ} (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let g := euclideanGradientAt (fun z => (packedKernel K z).toReal) (Fin.append u v)
  (fun i => g (Fin.castAdd n i), fun j => g (Fin.natAdd m j))

/-- A kernel has a linear directional derivative if one pair of coordinate vectors represents
all its positive-ray directional limits at the given point. -/
def HasLinearDirectionalDerivativeAt {m n : ℕ}
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ a : Fin m → ℝ, ∃ b : Fin n → ℝ, ∀ d : Fin m → ℝ, ∀ e : Fin n → ℝ,
    HasDirectionalLimit K u v d e (((a ⬝ᵥ d) + (b ⬝ᵥ e) : ℝ) : EReal)

/-- In a pure second-block direction, the packed difference quotient is the difference
quotient of the second slice. -/
lemma packedQuotient_secondSlice
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (v : Fin n → ℝ) (vDir : Fin n → ℝ) (t : ℝ) :
    directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
        (Fin.append (0 : Fin m → ℝ) vDir) t =
      directionalDifferenceQuotientAt (K u) v vDir t := by
  -- The packed map `z ↦ K(z₁,z₂)` changes only in the `v` coordinates when the direction is
  -- `Fin.append 0 vDir`.
  -- First reduce both quotients to the same explicit pointwise update of the second block.
  have hvUpdate : v + t • vDir = (fun j : Fin n => v j + t * vDir j) := by
    funext j
    simp [Pi.add_apply, Pi.smul_apply]
  simp [packedKernel, directionalDifferenceQuotientAt, hvUpdate, Pi.add_apply, Pi.smul_apply]

/-- The quotient along a concatenated direction is the mixed directional quotient of the
kernel along its two component directions. -/
lemma packedQuotient_eq
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (uDir : Fin m → ℝ) (vDir : Fin n → ℝ) (t : ℝ) :
    directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
        (Fin.append uDir vDir) t =
      directionalDifferenceQuotient K u v uDir vDir t := by
  have huUpdate : u + t • uDir = (fun i : Fin m => u i + t * uDir i) := by
    funext i
    simp [Pi.add_apply, Pi.smul_apply]
  have hvUpdate : v + t • vDir = (fun j : Fin n => v j + t * vDir j) := by
    funext j
    simp [Pi.add_apply, Pi.smul_apply]
  -- The packed map and the saddle quotient evaluate the same translated point.
  simp [directionalDifferenceQuotientAt, directionalDifferenceQuotient,
    packedKernel, huUpdate, hvUpdate, Pi.add_apply, Pi.smul_apply]

/-- At a finite base point, the reflected first-slice quotient is the negative of the packed
quotient in the reflected first-block direction. -/
lemma reflectedFirstSlice_quotient_eq_neg_packed
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (uDir : Fin m → ℝ) (t : ℝ) :
    directionalDifferenceQuotientAt (fun x : Fin m → ℝ => -K (-x) v) (-u) uDir t =
      -directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
        (Fin.append (-uDir) (0 : Fin n → ℝ)) t := by
  have harg :
      -((-u) + t • uDir) = u + t • (-uDir) := by
    -- Reflecting the translated point moves the sign onto the direction.
    funext i
    simp [Pi.add_apply, Pi.smul_apply]
    ring
  have hnegNumerator :
      -K (u + -(t • uDir)) v - -K u v =
        -(K (u + -(t • uDir)) v - K u v) := by
    -- Base-point finiteness is enough to rewrite the reflected numerator as a negated quotient
    -- numerator; the shifted value may still be infinite.
    calc
      -K (u + -(t • uDir)) v - -K u v =
          -K (u + -(t • uDir)) v + K u v := by
            rw [sub_eq_add_neg, neg_neg]
      _ = -(K (u + -(t • uDir)) v - K u v) := by
            symm
            exact EReal.neg_sub (Or.inr hFinite.2) (Or.inr hFinite.1)
  have hReflected :
      directionalDifferenceQuotientAt (fun x : Fin m → ℝ => -K (-x) v) (-u) uDir t =
        (-(K (u + -(t • uDir)) v - K u v)) / (t : EReal) := by
    -- Unfold the reflected quotient after rewriting the translated argument explicitly.
    simp [directionalDifferenceQuotientAt, harg, hnegNumerator, Pi.add_apply, Pi.smul_apply]
  have hPacked :
      directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
          (Fin.append (-uDir) (0 : Fin n → ℝ)) t =
        (K (u + -(t • uDir)) v - K u v) / (t : EReal) := by
    -- The packed direction only perturbs the first block, with the second block fixed at `v`.
    have huUpdate : u + -(t • uDir) = (fun i : Fin m => u i + -(t * uDir i)) := by
      funext i
      simp [Pi.add_apply, Pi.smul_apply]
    simp [directionalDifferenceQuotientAt, packedKernel, huUpdate, Pi.add_apply, Pi.smul_apply]
  -- Both quotients are the same numerator, up to the outer negation.
  rw [hReflected, hPacked]
  simp [div_eq_mul_inv, EReal.neg_mul]

/-- The positive first-slice basis direction is reflected to the negative packed basis direction. -/
lemma reflectedFirstBasis_quotient_eq_neg_packedNegBasis
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (i : Fin m) (t : ℝ) :
    directionalDifferenceQuotientAt (fun x : Fin m → ℝ => -K (-x) v) (-u)
        (Pi.single i (1 : ℝ)) t =
      -directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
        (-(Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ)) t := by
  classical
  have hdir :
      (Fin.append (-(Pi.single i (1 : ℝ) : Fin m → ℝ)) (0 : Fin n → ℝ) :
          Fin (m + n) → ℝ) =
        -(Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ) := by
    -- Identify the first and second packed blocks with the corresponding coordinates of the
    -- target packed basis vector, then reassemble them via `Fin.append_castAdd_natAdd`.
    calc
      (Fin.append (-(Pi.single i (1 : ℝ) : Fin m → ℝ)) (0 : Fin n → ℝ) :
          Fin (m + n) → ℝ) =
          Fin.append
            (fun i' : Fin m =>
              (-(Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ)) (Fin.castAdd n i'))
            (fun j : Fin n =>
              (-(Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ)) (Fin.natAdd m j)) := by
            apply congrArg₂ Fin.append
            · funext x
              simp [Pi.single_apply, Pi.neg_apply]
            · funext x
              have hne : Fin.natAdd m x ≠ Fin.castAdd n i := by
                intro h
                have hval := congrArg Fin.val h
                simp [Fin.natAdd, Fin.castAdd] at hval
                omega
              simp [Pi.single_apply, Pi.neg_apply, hne]
      _ = -(Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ) := by
            simpa using
              (Fin.append_castAdd_natAdd
                (f := -(Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ)))
  -- Specialize the reflected quotient identity to the positive first-block basis direction.
  simpa [hdir] using
    (reflectedFirstSlice_quotient_eq_neg_packed
      (K := K) (u := u) (v := v) hFinite (Pi.single i (1 : ℝ)) t)

/-- The negative first-slice basis direction is reflected to the positive packed basis direction. -/
lemma reflectedNegFirstBasis_quotient_eq_neg_packedBasis
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (i : Fin m) (t : ℝ) :
    directionalDifferenceQuotientAt (fun x : Fin m → ℝ => -K (-x) v) (-u)
        (-(Pi.single i (1 : ℝ) : Fin m → ℝ)) t =
      -directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
        (Pi.single (Fin.castAdd n i) (1 : ℝ)) t := by
  classical
  have hdir :
      (Fin.append (Pi.single i (1 : ℝ)) (0 : Fin n → ℝ) : Fin (m + n) → ℝ) =
        (Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ) := by
    -- Flipping the reflected direction turns the packed first block into the positive basis
    -- vector with zero second block.
    calc
      (Fin.append (Pi.single i (1 : ℝ)) (0 : Fin n → ℝ) : Fin (m + n) → ℝ) =
          Fin.append
            (fun i' : Fin m =>
              (Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ) (Fin.castAdd n i'))
            (fun j : Fin n =>
              (Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ) (Fin.natAdd m j)) := by
            apply congrArg₂ Fin.append
            · funext x
              simp [Pi.single_apply]
            · funext x
              have hne : Fin.natAdd m x ≠ Fin.castAdd n i := by
                intro h
                have hval := congrArg Fin.val h
                simp [Fin.natAdd, Fin.castAdd] at hval
                omega
              simp [Pi.single_apply, hne]
      _ = (Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ) := by
            simpa using
              (Fin.append_castAdd_natAdd
                (f := (Pi.single (Fin.castAdd n i) (1 : ℝ) : Fin (m + n) → ℝ)))
  -- Specialize the same identity to the negative first-block basis direction.
  simpa [hdir, neg_neg] using
    (reflectedFirstSlice_quotient_eq_neg_packed
      (K := K) (u := u) (v := v) hFinite (-(Pi.single i (1 : ℝ) : Fin m → ℝ)) t)

/-- For a differentiable packed kernel and a nonzero first-block direction, the reflected
first-slice quotient is eventually the negative packed quotient along the reflected axis. -/
lemma reflectedFirstSlice_quotient_eventuallyEq
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (v : Fin n → ℝ) (uDir : Fin m → ℝ)
    (hDiff : is_differentiable_at (packedKernel K) (Fin.append u v))
    (huDir_ne : uDir ≠ 0) :
    Filter.EventuallyEq
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun t =>
        directionalDifferenceQuotientAt (fun x : Fin m → ℝ => -K (-x) v) (-u) uDir t)
      (fun t =>
        -directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v)
          (Fin.append (-uDir) (0 : Fin n → ℝ)) t) := by
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), K (u + t • (-uDir)) v ≠ (⊤ : EReal) ∧
        K (u + t • (-uDir)) v ≠ (⊥ : EReal) := by
    have hray : Tendsto (fun t : ℝ => Fin.append u v + t • Fin.append (-uDir) (0 : Fin n → ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 (Fin.append u v)) := by
      have hc : ContinuousAt
          (fun t : ℝ => Fin.append u v + t • Fin.append (-uDir) (0 : Fin n → ℝ)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have he := hray.eventually (mem_interior_iff_mem_nhds.mp hDiff.1)
    filter_upwards [he] with t ht
    have ht' := mem_finite_domain_iff.mp ht
    have hupdate : u + t • (-uDir) = (fun i => u i - t * uDir i) := by
      ext i
      simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg]
    rw [hupdate]
    simpa [packedKernel, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg] using ht'
  filter_upwards [hnear] with t ht
  have harg : -((-u) + t • uDir) = u + t • (-uDir) := by
    simp [add_comm]
  rw [packedQuotient_eq]
  simp only [directionalDifferenceQuotientAt, directionalDifferenceQuotient, smul_zero,
    add_zero, harg, neg_neg]
  simp only [div_eq_mul_inv]
  rw [← EReal.neg_mul, EReal.neg_sub (Or.inl ht.2) (Or.inl ht.1),
    sub_eq_add_neg, neg_neg]

private lemma unique_of_linear_upperDerivative {k : ℕ}
    {f : (Fin k → ℝ) → EReal} {x g : Fin k → ℝ}
    (hf : ConvexFunction f) (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (h : ∀ d, upperDirectionalDerivativeAt f x d = ((g ⬝ᵥ d : ℝ) : EReal)) :
    dotProductEquiv ℝ (Fin k) g ∈ subgradientInequalitySet f x ∧
      ∀ w, dotProductEquiv ℝ (Fin k) w ∈ subgradientInequalitySet f x → w = g := by
  constructor
  · apply (ERealConvex.directional_subdiff_spec f hf x hx _).1.mpr
    intro d
    simp [h d, dotProductEquiv_apply_apply, dotProduct_comm]
  · intro w hw
    have hle := (ERealConvex.directional_subdiff_spec f hf x hx _).1.mp hw
    apply (dotProductEquiv ℝ (Fin k)).injective
    apply LinearMap.ext
    intro d
    have hpos := hle d
    have hneg := hle (-d)
    rw [h] at hpos hneg
    exact le_antisymm
      (by simpa [dotProductEquiv_apply_apply, dotProduct_comm] using hpos)
      (by simpa [dotProductEquiv_apply_apply, dotProduct_neg, dotProduct_comm] using hneg)

/-- For a globally concave–convex kernel, differentiability of the packed map identifies
the two gradient blocks as the unique first supergradient and second subgradient. -/
lemma uniquePartials_of_packedDifferentiable
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    (hDiff : is_differentiable_at (packedKernel K) (Fin.append u v)) :
    let grad : (Fin m → ℝ) × (Fin n → ℝ) :=
      packedGradientAt K u v
    (grad.1 ∈ firstSupergradients K u v ∧
        ∀ uStar : Fin m → ℝ, uStar ∈ firstSupergradients K u v →
          uStar = grad.1) ∧
      (grad.2 ∈ secondSubgradients K u v ∧
        ∀ vStar : Fin n → ℝ, vStar ∈ secondSubgradients K u v →
          vStar = grad.2) := by
  dsimp only [packedGradientAt]
  let g := euclideanGradientAt (fun z => (packedKernel K z).toReal) (Fin.append u v)
  let gu : Fin m → ℝ := fun i => g (Fin.castAdd n i)
  let gv : Fin n → ℝ := fun j => g (Fin.natAdd m j)
  have hbase : K u v ≠ ⊤ ∧ K u v ≠ ⊥ := by
    simpa using mem_finite_domain_iff.mp (interior_subset hDiff.1)
  have hpacked (d : Fin (m + n) → ℝ) :
      Tendsto (directionalDifferenceQuotientAt (packedKernel K) (Fin.append u v) d)
        (𝓝[>] (0 : ℝ)) (𝓝 ((g ⬝ᵥ d : ℝ) : EReal)) := by
    have hline := hDiff.2.hasFDerivAt.hasLineDerivAt d
    rw [fderiv_apply_eq_dot_euclideanGradientAt] at hline
    exact has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt hDiff.1 hline
  have hdot (d : Fin m → ℝ) (e : Fin n → ℝ) :
      g ⬝ᵥ Fin.append d e = gu ⬝ᵥ d + gv ⬝ᵥ e := by
    simpa [gu, gv, dotProduct_comm] using Fin.dotProduct_append_blocks d e g
  have hf := convex_reflectedFirstSlice hK.1 v
  have hfinite := finite_reflectedFirstSlice hbase
  have hfirst (d : Fin m → ℝ) :
      upperDirectionalDerivativeAt (fun x => -K (-x) v) (-u) d = ((gu ⬝ᵥ d : ℝ) : EReal) := by
    have hconv := convex_directionalDerivative_monotone_exists_and_sublinear _ hf _ hfinite
    by_cases hd : d = 0
    · simpa [hd] using hconv.2.2.2.1
    have hl := (hpacked (Fin.append (-d) 0)).neg.congr'
      (reflectedFirstSlice_quotient_eventuallyEq u v d hDiff hd).symm
    rw [hdot] at hl
    simpa [dotProduct_neg] using tendsto_nhds_unique (hconv.1 d).2.1 hl
  have hsecond (d : Fin n → ℝ) :
      upperDirectionalDerivativeAt (K u) v d = ((gv ⬝ᵥ d : ℝ) : EReal) := by
    have hconv := convex_directionalDerivative_monotone_exists_and_sublinear _ (hK.2 u) _ hbase
    have hl := (hpacked (Fin.append 0 d)).congr'
      (Filter.Eventually.of_forall fun t => packedQuotient_secondSlice (K := K) u v d t)
    rw [hdot] at hl
    simpa using tendsto_nhds_unique (hconv.1 d).2.1 hl
  obtain ⟨ha, hau⟩ := unique_of_linear_upperDerivative hf hfinite hfirst
  obtain ⟨hb, hbu⟩ := unique_of_linear_upperDerivative (hK.2 u) hbase hsecond
  exact ⟨⟨mem_subgradient_iff_mem_firstSupergradients.mp ha,
      fun w hw => hau w (mem_subgradient_iff_mem_firstSupergradients.mpr hw)⟩,
    ⟨mem_secondSubgradients_iff.mpr hb, fun w hw => hbu w (mem_secondSubgradients_iff.mp hw)⟩⟩

/-- If the product of the first and second supporting sets has exactly one element, both
supporting sets are singletons. -/
lemma singletonPartials_of_uniqueSubgradient
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (huniq :
      ∃! g : (Fin m → ℝ) × (Fin n → ℝ), g ∈ (firstSupergradients K u v ×ˢ secondSubgradients K u v)) :
    ∃ uStar : Fin m → ℝ, ∃ vStar : Fin n → ℝ,
      firstSupergradients K u v = {uStar} ∧
        secondSubgradients K u v = {vStar} := by
  classical
  rcases huniq with ⟨g0, hg0, hguniq⟩
  refine ⟨g0.1, g0.2, ?_, ?_⟩
  · -- First component set is a singleton.
    ext uStar
    constructor
    · intro huStar
      have : (uStar, g0.2) ∈ (firstSupergradients K u v ×ˢ secondSubgradients K u v) := by
        exact ⟨huStar, hg0.2⟩
      have hEq : (uStar, g0.2) = g0 := hguniq (uStar, g0.2) this
      simpa using congrArg Prod.fst hEq
    · intro huStar
      have : uStar = g0.1 := by simpa using huStar
      simpa [this] using hg0.1
  · -- Second component set is a singleton.
    ext vStar
    constructor
    · intro hvStar
      have : (g0.1, vStar) ∈ (firstSupergradients K u v ×ˢ secondSubgradients K u v) := by
        exact ⟨hg0.1, hvStar⟩
      have hEq : (g0.1, vStar) = g0 := hguniq (g0.1, vStar) this
      simpa using congrArg Prod.snd hEq
    · intro hvStar
      have : vStar = g0.2 := by simpa using hvStar
      simpa [this] using hg0.2

private lemma singleton_subgradient_data {k : ℕ}
    {f : (Fin k → ℝ) → EReal} {x g : Fin k → ℝ}
    (hf : ConvexFunction f) (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (hg : (dotProductEquiv ℝ (Fin k)) ⁻¹' subgradientInequalitySet f x = {g}) :
    x ∈ interior (finite_domain f) ∧
      ∀ d, upperDirectionalDerivativeAt f x d = ((g ⬝ᵥ d : ℝ) : EReal) := by
  have hmem : dotProductEquiv ℝ (Fin k) g ∈ subgradientInequalitySet f x := by
    change g ∈ (dotProductEquiv ℝ (Fin k)) ⁻¹' subgradientInequalitySet f x
    rw [hg]
    simp
  have hp := ERealConvex.proper_of_mem_subdiff f hf x hx _ hmem
  have hs := ERealConvex.subdifferential_domain_spec f hp x
  have hi : x ∈ interior (effectiveDomain Set.univ f) := hs.2.2.1.mp
    ⟨⟨_, hmem⟩, by rw [hg]; exact Bornology.isBounded_singleton⟩
  have heq : effectiveDomain Set.univ f = finite_domain f := by
    ext y
    rw [effectiveDomain_univ_eq_effective_domain, mem_finite_domain]
    exact ⟨fun hy => ⟨hy, hp.2.2 y (Set.mem_univ y)⟩, And.left⟩
  refine ⟨heq ▸ hi, fun d => ?_⟩
  have hri : x ∈ euclideanRelativeInterior_fin k (effectiveDomain Set.univ f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hi
  rw [(hs.2.1 hri).2.2.2 d, ← ERealConvex.coordinateSupport_subdiff, hg,
    SupportFunction.coordinate_apply, Set.image_singleton, sSup_singleton]

private lemma secondSubgradient_preimage {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {u : Fin m → ℝ} {v : Fin n → ℝ} :
    (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (K u) v =
      secondSubgradients K u v := by
  ext w
  exact mem_secondSubgradients_iff.symm

/-- At a finite base point of a globally concave–convex kernel, the infimum of admissible
first-axis limits is the pairing with its sole first supporting vector. -/
lemma firstAxisDerivative_of_singleton
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ} {uStar : Fin m → ℝ}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hFirstSingleton : firstSupergradients K u v = {uStar})
    (uDir : Fin m → ℝ) :
    sInf {L : EReal | HasDirectionalLimit K u v uDir 0 L} =
      ((((∑ i : Fin m, uStar i * uDir i) : ℝ) : EReal)) := by
  have h := (singleton_subgradient_data (convex_reflectedFirstSlice hK.1 v)
    (finite_reflectedFirstSlice hFinite) (subgradient_eq_firstSupergradients.trans hFirstSingleton)).2
  have hreflect := congrFun (reflectedDerivative_eq_sliceDerivative hK.1 hFinite) (-uDir)
  have heq : -(sInf {L : EReal | HasDirectionalLimit K u v uDir 0 L}) =
      -(((uStar ⬝ᵥ uDir : ℝ) : EReal)) := by
    simpa [reflectedDirectionalDerivative, h, dotProduct_neg] using hreflect
  exact neg_injective heq

/-- At a finite base point of a globally concave–convex kernel, the infimum of admissible
second-axis limits is the pairing with its sole second supporting vector. -/
lemma secondAxisDerivative_of_singleton
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ} {vStar : Fin n → ℝ}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hSecondSingleton : secondSubgradients K u v = {vStar})
    (vDir : Fin n → ℝ) :
    sInf {L : EReal | HasDirectionalLimit K u v 0 vDir L} =
      ((((∑ j : Fin n, vStar j * vDir j) : ℝ) : EReal)) := by
  have hv := (singleton_subgradient_data (hK.2 u) hFinite
    (secondSubgradient_preimage.trans hSecondSingleton)).2 vDir
  have hq : directionalDifferenceQuotient K u v 0 vDir =
      directionalDifferenceQuotientAt (K u) v vDir := by
    funext t
    simp [directionalDifferenceQuotient, directionalDifferenceQuotientAt]
  have hlim := (convex_directionalDerivative_monotone_exists_and_sublinear
    (K u) (hK.2 u) v hFinite).1 vDir |>.2.1
  have hset : {L : EReal | HasDirectionalLimit K u v 0 vDir L} =
      {upperDirectionalDerivativeAt (K u) v vDir} := by
    ext L
    change HasDirectionalLimit K u v 0 vDir L ↔ L = _
    rw [HasDirectionalLimit, hq]
    exact ⟨fun h => tendsto_nhds_unique h.2.2 hlim, fun h => ⟨hFinite.1, hFinite.2, h ▸ hlim⟩⟩
  rw [hset, sInf_singleton]
  exact hv

private lemma differentiable_of_singleton_subgradient {k : ℕ}
    {f : (Fin k → ℝ) → EReal} {x g : Fin k → ℝ}
    (hf : ConvexFunction f) (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (hg : (dotProductEquiv ℝ (Fin k)) ⁻¹' subgradientInequalitySet f x = {g}) :
    is_differentiable_at f x := by
  obtain ⟨hi, hpair⟩ := singleton_subgradient_data hf hx hg
  refine ⟨hi, (hasFDerivAt_toReal_of_directionalDerivativeEq_apply f x
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hf) hi
    (g := dotProductStrongDual g) ?_).differentiableAt⟩
  intro d
  have hlim := (convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx).1 d |>.2.1
  simpa only [dotProductStrongDual_apply] using
    (directional_derivative_eq_of_has_directional_derivative_at hlim).trans (hpair d)

/-- At a finite base point, singleton partial supporting sets of a globally concave–convex
kernel give differentiability of the reflected first slice at `-u` and the second slice at `v`. -/
lemma sliceDifferentiable_of_singletonPartials
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    {uStar : Fin m → ℝ} {vStar : Fin n → ℝ}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hFirstSingleton : firstSupergradients K u v = {uStar})
    (hSecondSingleton : secondSubgradients K u v = {vStar}) :
    is_differentiable_at (fun x : Fin m → ℝ => -K (-x) v) (-u) ∧
      is_differentiable_at (K u) v := by
  exact ⟨differentiable_of_singleton_subgradient (convex_reflectedFirstSlice hK.1 v)
      (finite_reflectedFirstSlice hFinite) (subgradient_eq_firstSupergradients.trans hFirstSingleton),
    differentiable_of_singleton_subgradient (hK.2 u) hFinite
      (secondSubgradient_preimage.trans hSecondSingleton)⟩

/-- At a finite base point, singleton partial supporting sets of a globally concave–convex
kernel give open convex neighborhoods on which the two central slices are finite. -/
lemma sliceFiniteNeighborhoods_of_singletonPartials
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    {uStar : Fin m → ℝ} {vStar : Fin n → ℝ}
    (hK : ((∀ b, ConvexFunction (fun a => -K a b)) ∧ (∀ a, ConvexFunction (K a))))
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hFirstSingleton : firstSupergradients K u v = {uStar})
    (hSecondSingleton : secondSubgradients K u v = {vStar}) :
    ∃ C : Set (Fin m → ℝ), ∃ D : Set (Fin n → ℝ),
      IsOpen C ∧ u ∈ C ∧ Convex ℝ C ∧
        (∀ x ∈ C, K x v ≠ (⊤ : EReal) ∧ K x v ≠ (⊥ : EReal)) ∧
      IsOpen D ∧ v ∈ D ∧ Convex ℝ D ∧
        (∀ y ∈ D, K u y ≠ (⊤ : EReal) ∧ K u y ≠ (⊥ : EReal)) := by
  obtain ⟨hfirst, hsecond⟩ :=
    sliceDifferentiable_of_singletonPartials hK hFinite hFirstSingleton hSecondSingleton
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hfirst.1)
  obtain ⟨s, hs, hball'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hsecond.1)
  refine ⟨Metric.ball u r, Metric.ball v s, Metric.isOpen_ball, Metric.mem_ball_self hr,
    convex_ball _ _, ?_, Metric.isOpen_ball, Metric.mem_ball_self hs, convex_ball _ _, ?_⟩
  · intro x hx
    have hx' : -x ∈ Metric.ball (-u) r := by simpa [Metric.mem_ball] using hx
    have hfin := mem_finite_domain_iff.mp (hball hx')
    have ht : -K x v ≠ ⊤ := by simpa only [neg_neg] using hfin.1
    have hb : -K x v ≠ ⊥ := by simpa only [neg_neg] using hfin.2
    exact ⟨by simpa using hb, by simpa using ht⟩
  · intro y hy
    exact mem_finite_domain_iff.mp (hball' hy)

/-- At a finite base point of a globally concave–convex kernel with singleton partial
supporting sets, a uniform positive radius keeps all four reflected axis values
finite along the given directions `du` and `dv`. -/
theorem reflectedAxesFinite_of_singletonPartials
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    {uStar : Fin m → ℝ} {vStar : Fin n → ℝ}
    (du : Fin m → ℝ) (dv : Fin n → ℝ)
    (hK : (∀ b, ConvexFunction (fun a => -K a b)) ∧
      (∀ a, ConvexFunction (K a)))
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hFirstSingleton : firstSupergradients K u v = {uStar})
    (hSecondSingleton : secondSubgradients K u v = {vStar}) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t : ℝ, 0 < t → t < ρ →
        (K (u + t • du) v ≠ (⊤ : EReal) ∧ K (u + t • du) v ≠ (⊥ : EReal)) ∧
          (K (u - t • du) v ≠ (⊤ : EReal) ∧ K (u - t • du) v ≠ (⊥ : EReal)) ∧
            (K u (v + t • dv) ≠ (⊤ : EReal) ∧ K u (v + t • dv) ≠ (⊥ : EReal)) ∧
              (K u (v - t • dv) ≠ (⊤ : EReal) ∧ K u (v - t • dv) ≠ (⊥ : EReal)) := by
  rcases
      Bifunction.sliceFiniteNeighborhoods_of_singletonPartials
        (K := K) (u := u) (v := v) (uStar := uStar) (vStar := vStar)
        hK hFinite hFirstSingleton hSecondSingleton with
    ⟨C0, D0, hC0open, huC0, _hC0conv, hFirstFinite, hD0open, hvD0, _hD0conv, hSecondFinite⟩
  obtain ⟨ρ, hρpos, hsteps⟩ :=
    exists_pos_radius_mem_reflected_rays (hC0open.mem_nhds huC0) (hD0open.mem_nhds hvD0) du dv
  refine ⟨ρ, hρpos, ?_⟩
  intro t ht htρ
  obtain ⟨huPlus, huMinus, hvPlus, hvMinus⟩ := hsteps t ht htρ
  exact ⟨hFirstFinite _ huPlus, hFirstFinite _ huMinus, hSecondFinite _ hvPlus,
    hSecondFinite _ hvMinus⟩

end Bifunction
