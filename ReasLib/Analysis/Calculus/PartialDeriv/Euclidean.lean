/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import ReasLib.Analysis.Calculus.LineDeriv.FDeriv
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial derivatives and Jacobians in Euclidean space

A partial derivative within a set is a limit of difference quotients along a
coordinate line at an interior point. The module relates these limits to line
derivatives, identifies the entries of the Jacobian, and recovers partial
derivatives by applying a Fréchet derivative to the coordinate vectors.

Continuous partial derivatives on an open domain yield a Fréchet derivative.
Its action on a direction is the sum of the partial derivatives weighted by
the direction's coordinates, equivalently multiplication by the Jacobian.
-/

@[expose] public section

open scoped Topology BigOperators

namespace ReasLib

/-- The difference quotient for the partial derivative of `f` with respect to the
`j`-th coordinate at `x₀`. -/
noncomputable def partialDifferenceQuotient
    {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    ℝ → EuclideanSpace ℝ (Fin m) :=
  fun t =>
    t⁻¹ • (f (x₀ + t • (EuclideanSpace.single j 1)) - f x₀)

/-- The point `x₀` is interior to `E`, and the difference quotient of `f` in the `j`-th
coordinate direction tends to `L` along nonzero times whose line points belong to `E`. -/
def HasPartialDerivWithinAt
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (j : Fin n)
    (L : EuclideanSpace ℝ (Fin m)) : Prop :=
  x₀ ∈ interior E ∧
    Filter.Tendsto
      (partialDifferenceQuotient f x₀ j)
      (nhdsWithin (0 : ℝ)
        {t : ℝ |
          t ≠ 0 ∧ x₀ + t • (EuclideanSpace.single j 1) ∈ E})
      (𝓝 L)

/-- Every point of `E` is interior, and for each coordinate `j` an ambient map
continuous on `E` gives the within-`E` partial derivative of `f` at every point of `E`. -/
def HasContinuousPartialsOn
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  E ⊆ interior E ∧
    ∀ j : Fin n,
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        (∀ x, x ∈ E → HasPartialDerivWithinAt E f x j (g x)) ∧ ContinuousOn g E

/-- Given `x₀ ∈ E` and existence of the coordinate partials of `f` within `E`,
the Jacobian has the `i`-th component of the `j`-th partial in row `i`, column `j`. -/
noncomputable def jacobianWithinAt
    {n m : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hpartial : x₀ ∈ E ∧ ∀ j : Fin n,
      ∃ L : EuclideanSpace ℝ (Fin m), HasPartialDerivWithinAt E f x₀ j L) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (Classical.choose (hpartial.2 j)) i

/-- The `j`-th partial derivative within `E` is the line derivative along the `j`-th
standard basis vector, together with interior membership of the base point. -/
theorem hasPartialDerivWithinAt_iff_hasLineDerivWithinAt
    {n m : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {j : Fin n} {L : EuclideanSpace ℝ (Fin m)} :
    HasPartialDerivWithinAt E f x₀ j L ↔
      x₀ ∈ interior E ∧ HasLineDerivWithinAt ℝ f L E x₀ (EuclideanSpace.single j 1) := by
  unfold HasPartialDerivWithinAt partialDifferenceQuotient
  rw [hasLineDerivWithinAt_iff_tendsto_directionalQuotient]

/-- At an interior point, the partial derivative within a set in a fixed coordinate direction
has a unique value. -/
theorem HasPartialDerivWithinAt.unique
    {n m : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {j : Fin n} {L M : EuclideanSpace ℝ (Fin m)}
    (hL : HasPartialDerivWithinAt E f x₀ j L) (hM : HasPartialDerivWithinAt E f x₀ j M) :
    L = M := by
  have hE : E ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hL.1
  have hcont : Continuous (fun t : ℝ => x₀ + t • EuclideanSpace.single j 1) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htimes : ∀ᶠ t : ℝ in 𝓝 0, x₀ + t • EuclideanSpace.single j 1 ∈ E :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hE)
  exact ((hasPartialDerivWithinAt_iff_hasLineDerivWithinAt.mp hL).2.hasLineDerivAt' htimes).unique
    ((hasPartialDerivWithinAt_iff_hasLineDerivWithinAt.mp hM).2.hasLineDerivAt' htimes)

/-- The entry in row `i`, column `j` of the within-set Jacobian is the `i`-th component
of any value `L` of the within-set `j`-th partial derivative. -/
theorem jacobianWithinAt_apply
    {n m : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hpartial : x₀ ∈ E ∧ ∀ j : Fin n,
      ∃ L : EuclideanSpace ℝ (Fin m), HasPartialDerivWithinAt E f x₀ j L)
    (i : Fin m) (j : Fin n) {L : EuclideanSpace ℝ (Fin m)}
    (hL : HasPartialDerivWithinAt E f x₀ j L) :
    jacobianWithinAt E f x₀ hpartial i j = L i :=
  congrArg (fun z : EuclideanSpace ℝ (Fin m) => z i)
    ((Classical.choose_spec (hpartial.2 j)).unique hL)

/-- At an interior point of `E`, the vector-valued `j`-th partial derivative equals
`L` exactly when the constrained scalar quotient for each component `k` tends to `L k`. -/
theorem hasPartialDerivWithinAt_iff_components
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {j : Fin n}
    {L : EuclideanSpace ℝ (Fin m)}
    :
    HasPartialDerivWithinAt E f x₀ j L ↔
    x₀ ∈ interior E ∧
      ∀ k : Fin m,
        Filter.Tendsto
          (fun t : ℝ =>
            t⁻¹ *
              (((fun x : EuclideanSpace ℝ (Fin n) => (f x) k)
                  (x₀ + t • (EuclideanSpace.single j 1))) -
                ((fun x : EuclideanSpace ℝ (Fin n) => (f x) k) x₀)))
          (nhdsWithin (0 : ℝ)
            {t : ℝ |
              t ≠ 0 ∧ x₀ + t • (EuclideanSpace.single j 1) ∈ E})
          (𝓝 (L k)) := by
  simp only [HasPartialDerivWithinAt, EuclideanSpace.tendsto_iff_coordinates,
    partialDifferenceQuotient, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- If `f` has Fréchet derivative `f'` at `x₀` within `E`, then its `j`-th partial derivative at
`x₀` exists and equals `f' e_j`. -/
theorem hasFDerivWithinAt_hasPartialDerivWithinAt
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (j : Fin n) :
    HasPartialDerivWithinAt E f x₀ j
      (f' (EuclideanSpace.single j 1)) := by
  exact ⟨hx₀, hfd.tendsto_directionalQuotientWithin_punctured (v := EuclideanSpace.single j 1) hx₀⟩

/-- An ambient Fréchet derivative `f'` at an interior point of `E` gives the `j`-th
partial derivative within `E` by evaluation on the `j`-th standard basis vector. -/
theorem hasFDerivAt_hasPartialDerivWithinAt
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivAt f f' x₀)
    (j : Fin n) :
    HasPartialDerivWithinAt E f x₀ j
      (f' (EuclideanSpace.single j 1)) := by
  exact hasFDerivWithinAt_hasPartialDerivWithinAt hx₀ hfd.hasFDerivWithinAt j

/-- If `f` has a within-set Fréchet derivative at an interior point and its coordinate
partials there are `L j`, the punctured directional quotient along `v` tends to
the sum of the partials weighted by the coordinates of `v`. -/
theorem tendsto_directionalQuotientWithin_sum_partials
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ interior E)
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivWithinAt f f' E x₀)
    (L : Fin n → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, HasPartialDerivWithinAt E f x₀ j (L j))
    (v : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 (∑ j : Fin n, v j • L j)) := by
  have hL (j : Fin n) : L j = f' (EuclideanSpace.single j 1) :=
    (hpartial j).unique (hasFDerivWithinAt_hasPartialDerivWithinAt hx₀ hfd j)
  have hsum : f' v = ∑ j : Fin n, v j • L j := by
    rw [f'.apply_eq_sum_euclideanBasis v]
    exact Finset.sum_congr rfl (fun j _ => congrArg (v j • ·) (hL j).symm)
  rw [← hsum]
  exact hfd.tendsto_directionalQuotientWithin_punctured hx₀

/-- If `x₀ ∈ E` and `Df` represents the within-set Fréchet derivative `f'` in
standard coordinates, the punctured directional quotient along `v` tends to the
Euclidean vector with coordinates `Df *ᵥ v`. This vector equals `f' v`, which is the
sum of the images of the standard basis vectors weighted by the coordinates of `v`. -/
theorem tendsto_directionalQuotientWithin_jacobian_mulVec_and_sum
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ E)
    (hfd : HasFDerivWithinAt f f' E x₀)
    (Df : Matrix (Fin m) (Fin n) ℝ)
    (hDf :
      ∀ w : EuclideanSpace ℝ (Fin n),
        f' w =
          (EuclideanSpace.equiv (Fin m) ℝ).symm
            (Matrix.mulVec Df ((EuclideanSpace.equiv (Fin n) ℝ) w)))
    (v : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ E})
      (𝓝 ((EuclideanSpace.equiv (Fin m) ℝ).symm
        (Matrix.mulVec Df ((EuclideanSpace.equiv (Fin n) ℝ) v)))) ∧
      (EuclideanSpace.equiv (Fin m) ℝ).symm
        (Matrix.mulVec Df ((EuclideanSpace.equiv (Fin n) ℝ) v)) = f' v ∧
      f' v = ∑ j : Fin n, v j • f' (EuclideanSpace.single j 1) := by
  have hdir := hasLineDerivWithinAt_iff_tendsto_directionalQuotient.mp
    (hfd.hasLineDerivWithinAt v)
  refine ⟨?_, (hDf v).symm, f'.apply_eq_sum_euclideanBasis v⟩
  rw [← hDf v]
  exact hdir

/-- The continuous linear map formed from the coordinate partials evaluates to the
finite sum `∑ j, v j • g j x₀`. -/
private lemma coordinateDerivativeCandidate_apply
    {n m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    let f'fun : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ∑ j : Fin n,
        ContinuousLinearMap.smulRight (ContinuousLinearMap.proj j)
          ((EuclideanSpace.equiv (Fin m) ℝ) (g j x₀))
    let f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
        (f'fun.comp ((EuclideanSpace.equiv (Fin n) ℝ) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))
    f' v =
      ∑ j : Fin n, v j • g j x₀ := by
  intro f'fun f'
  ext i
  simp [f', f'fun, mul_comm, mul_left_comm, mul_assoc]

/-- From interiority of `x₀` in `F` and `F ⊆ E`, there is a positive
radius ball around `x₀` contained in both `F` and `E`. -/
private lemma exists_ball_subset_of_mem_interior_of_subset
    {n : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hFE : F ⊆ E)
    (hx₀ : x₀ ∈ interior F) :
    ∃ r > 0, Metric.ball x₀ r ⊆ F ∧ Metric.ball x₀ r ⊆ E := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀) with ⟨r, hrpos, hballF⟩
  refine ⟨r, hrpos, hballF, ?_⟩
  exact Set.Subset.trans hballF hFE

/-- Continuity of a fixed partial-derivative field within `F` gives
an `ε`-`δ` estimate at `x₀` for that coordinate field. -/
private lemma exists_partial_closeness_radius
    {n m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) F x₀)
    {j : Fin n}
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ x, x ∈ F → dist x x₀ < δ → ‖g j x - g j x₀‖ < ε := by
  rcases (Metric.continuousWithinAt_iff.mp (hcont j)) ε hε with ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, ?_⟩
  intro x hxF hdist
  have hdistg : dist (g j x) (g j x₀) < ε := hδ hxF hdist
  simpa [dist_eq_norm] using hdistg

/-- Each within-`E` partial derivative hypothesis at a point `x ∈ F`
upgrades to a one-variable derivative statement along the coordinate line through `x` in
direction `e_j`, at parameter value `0`. -/
private lemma hasDerivWithinAt_coordinateLine_zero
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ F → ReasLib.HasPartialDerivWithinAt E f x j (g j x))
    {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ F) :
    HasDerivWithinAt
      (fun t : ℝ => f (x + t • (EuclideanSpace.single j (1 : ℝ))))
      (g j x)
      {t : ℝ | x + t • (EuclideanSpace.single j (1 : ℝ)) ∈ E}
      0 := by
  exact (hasPartialDerivWithinAt_iff_hasLineDerivWithinAt.mp (hpartial j x hx)).2


/-- Continuity of all coordinate partial-derivative fields at `x₀`
within `F` gives a single radius on which all coordinates are simultaneously `ε`-close,
and the same ball lies in both `F` and `E`. -/
private lemma exists_ball_uniform_partial_closeness
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hFE : F ⊆ E)
    (hx₀ : x₀ ∈ interior F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) F x₀)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0,
      Metric.ball x₀ r ⊆ F ∧
      Metric.ball x₀ r ⊆ E ∧
      ∀ j : Fin n, ∀ x, x ∈ Metric.ball x₀ r → ‖g j x - g j x₀‖ ≤ ε := by
  rcases exists_ball_subset_of_mem_interior_of_subset (hFE := hFE) (hx₀ := hx₀) with
    ⟨r0, hr0pos, hballF0, hballE0⟩
  by_cases hne : Nonempty (Fin n)
  · have hδexist :
      ∀ j : Fin n,
        ∃ δ > 0,
          ∀ x, x ∈ F → dist x x₀ < δ → ‖g j x - g j x₀‖ < ε := by
      intro j
      exact exists_partial_closeness_radius
        (g := g)
        (hcont := hcont)
        (j := j)
        (hε := hε)
    choose δ hδpos hδbound using hδexist
    let δmin : ℝ := Finset.univ.inf' (by simpa using hne) δ
    have hδminpos : 0 < δmin := by
      refine (Finset.lt_inf'_iff (s := Finset.univ) (H := by simpa using hne)).2 ?_
      intro j hj
      exact hδpos j
    refine ⟨min r0 δmin, lt_min hr0pos hδminpos, ?_, ?_, ?_⟩
    · intro x hx
      exact hballF0
        (Metric.mem_ball.mp (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))
    · intro x hx
      exact hballE0
        (Metric.mem_ball.mp (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))
    · intro j x hx
      have hxF : x ∈ F := hballF0
        (Metric.mem_ball.mp (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))
      have hdistδmin : dist x x₀ < δmin :=
        lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
      have hdistδj : dist x x₀ < δ j :=
        lt_of_lt_of_le hdistδmin
          (Finset.inf'_le (s := Finset.univ) (f := δ)
            (h := Finset.mem_univ j))
      exact le_of_lt (hδbound j x hxF hdistδj)
  · have hIsEmpty : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    refine ⟨r0, hr0pos, hballF0, hballE0, ?_⟩
    intro j
    exact False.elim (hIsEmpty.false j)

/-- Every vector in `ℝⁿ` is the sum of its coordinate components
along the standard basis vectors. -/
private lemma sum_smul_euclidean_single_eq
    {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, h j • (EuclideanSpace.single j (1 : ℝ))) = h := by
  simpa using
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).apply_eq_sum_euclideanBasis
      h).symm

/-- There is a global constant controlling the sum of coordinate
norms by the ambient Euclidean norm. -/
private lemma exists_sum_coord_norm_le
    {n : ℕ} :
    ∃ C > 0,
      ∀ h : EuclideanSpace ℝ (Fin n),
        (∑ j : Fin n, ‖h j‖) ≤ C * ‖h‖ := by
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  intro h
  calc
    (∑ j : Fin n, ‖h j‖) ≤ ∑ _j : Fin n, ‖h‖ :=
      Finset.sum_le_sum fun j _ => PiLp.norm_apply_le h j
    _ = (n : ℝ) * ‖h‖ := by simp [nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg h)


/-- If `η = ε / (2 * C)` and coordinate norms satisfy
`∑ j, ‖h j‖ ≤ C * ‖h‖`, then `η * (∑ j, ‖h j‖) ≤ ε * ‖h‖`. -/
private lemma scaled_sum_coord_norm_le
    {n : ℕ}
    {C ε : ℝ}
    (hCpos : 0 < C)
    (hεpos : 0 < ε)
    (hcoordBound :
      ∀ h : EuclideanSpace ℝ (Fin n),
        (∑ j : Fin n, ‖h j‖) ≤ C * ‖h‖)
    (h : EuclideanSpace ℝ (Fin n)) :
    let η : ℝ := ε / (2 * C)
    η * (∑ j : Fin n, ‖h j‖) ≤ ε * ‖h‖ := by
  intro η
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hη_nonneg : 0 ≤ η := by
    have htwoCpos : 0 < 2 * C := by positivity
    simp [η, le_of_lt (div_pos hεpos htwoCpos)]
  have hsumLe :
      η * (∑ j : Fin n, ‖h j‖) ≤ η * (C * ‖h‖) :=
    mul_le_mul_of_nonneg_left (hcoordBound h) hη_nonneg
  have hηC : η * C = ε / 2 := by
    unfold η
    field_simp [hCne]
  have hrewrite : η * (C * ‖h‖) = (ε / 2) * ‖h‖ := by
    calc
      η * (C * ‖h‖) = (η * C) * ‖h‖ := by ring
      _ = (ε / 2) * ‖h‖ := by rw [hηC]
  have hhalfLe : (ε / 2) * ‖h‖ ≤ ε * ‖h‖ := by
    have hhalfLe' : ε / 2 ≤ ε := by linarith [le_of_lt hεpos]
    exact mul_le_mul_of_nonneg_right hhalfLe' (norm_nonneg h)
  exact le_trans (le_trans hsumLe (le_of_eq hrewrite)) hhalfLe

/-- Nat-indexed coordinate-prefix path based at `x₀` with increment
vector `h`. -/
private noncomputable def coordinatePrefix
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + ∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))

/-- The Nat-indexed coordinate-prefix path starts at `x₀`. -/
private lemma coordinatePrefix_zero
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n)) :
    coordinatePrefix x₀ h 0 = x₀ := by
  simp [coordinatePrefix]

/-- One successor step in the Nat-indexed coordinate-prefix path adds the
next coordinate increment. -/
private lemma coordinatePrefix_succ
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n))
    {k : ℕ}
    (hk : k < n) :
    coordinatePrefix x₀ h (k + 1)
      = coordinatePrefix x₀ h k
        + h ⟨k, hk⟩ • (EuclideanSpace.single (⟨k, hk⟩ : Fin n) (1 : ℝ)) := by
  let kfin : Fin n := ⟨k, hk⟩
  have hcoeff :
      ∀ j : Fin n,
        (if (j : ℕ) < k + 1 then h j else 0)
          = (if (j : ℕ) < k then h j else 0) + (if j = kfin then h j else 0) := by
    intro j
    by_cases hjk : (j : ℕ) < k
    · have hjne : j ≠ kfin := by
        intro hEq
        have : (k : ℕ) < k := by simpa [kfin, hEq] using hjk
        exact (Nat.lt_irrefl k) this
      simp [hjk, Nat.lt_trans hjk (Nat.lt_succ_self k), hjne]
    · by_cases hjeq : j = kfin
      · subst hjeq
        simp [kfin, hk, hjk, Nat.lt_irrefl]
      · have hjneNat : (j : ℕ) ≠ k := by
          intro hEqNat
          apply hjeq
          exact Fin.ext hEqNat
        have hnotLtSucc : ¬ (j : ℕ) < k + 1 := by
          intro hlt
          have hle : (j : ℕ) ≤ k := Nat.le_of_lt_succ hlt
          rcases lt_or_eq_of_le hle with hlt' | hEqNat
          · exact hjk hlt'
          · exact hjneNat hEqNat
        simp [hjk, hjeq, hnotLtSucc]
  have hsumSplit :
      (∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
        = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
          + ∑ j : Fin n, (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ)) := by
    calc
      (∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
          = ∑ j : Fin n,
              ((if (j : ℕ) < k then h j else 0) + (if j = kfin then h j else 0))
                • (EuclideanSpace.single j (1 : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hcoeff j]
      _ = ∑ j : Fin n,
            ((if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))
              + (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ))) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [add_smul]
      _ = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
            + ∑ j : Fin n, (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ)) := by
              simp [Finset.sum_add_distrib]
  have hsingle :
      (∑ j : Fin n, (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
        = h kfin • (EuclideanSpace.single kfin (1 : ℝ)) := by
    classical
    simpa using
      (Fintype.sum_eq_single kfin
        (fun j hj => by simp [hj])
        (by simp))
  calc
    coordinatePrefix x₀ h (k + 1)
        = x₀ +
            ∑ j : Fin n,
              (if (j : ℕ) < k + 1 then h j else 0) • (EuclideanSpace.single j (1 : ℝ)) := rfl
    _ = x₀ +
          ((∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
            + ∑ j : Fin n, (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ))) := by
          rw [hsumSplit]
    _ = (x₀ +
          ∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ)))
          + ∑ j : Fin n, (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ)) := by
          abel_nf
    _ = coordinatePrefix x₀ h k
          + ∑ j : Fin n, (if j = kfin then h j else 0) • (EuclideanSpace.single j (1 : ℝ)) := rfl
    _ = coordinatePrefix x₀ h k
          + h kfin • (EuclideanSpace.single kfin (1 : ℝ)) := by
          rw [hsingle]

/-- The final Nat-indexed coordinate-prefix node is `x₀ + h`. -/
private lemma coordinatePrefix_at_top
    {n : ℕ}
    (x₀ h : EuclideanSpace ℝ (Fin n)) :
    coordinatePrefix x₀ h n = x₀ + h := by
  calc
    coordinatePrefix x₀ h n
        = x₀ + ∑ j : Fin n, h j • (EuclideanSpace.single j (1 : ℝ)) := by
            simp [coordinatePrefix, Fin.is_lt]
    _ = x₀ + h := by
          rw [sum_smul_euclidean_single_eq (n := n) h]

/-- One coordinate-segment increment has remainder controlled by
the uniform bound on the corresponding partial field along that segment. -/
private lemma norm_coordinateSegment_remainder_le
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ p : EuclideanSpace ℝ (Fin n)}
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {j : Fin n}
    {hj η r : ℝ}
    (hpartialLine :
      ∀ x, x ∈ F →
        HasDerivWithinAt
          (fun t : ℝ => f (x + t • (EuclideanSpace.single j (1 : ℝ))))
          (g j x)
          {t : ℝ | x + t • (EuclideanSpace.single j (1 : ℝ)) ∈ E}
          0)
    (hballF : Metric.ball x₀ r ⊆ F)
    (hclose : ∀ x, x ∈ Metric.ball x₀ r → ‖g j x - g j x₀‖ ≤ η)
    (hsegE : ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) hj →
      p + t • (EuclideanSpace.single j (1 : ℝ)) ∈ E)
    (hsegBall : ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) hj →
      p + t • (EuclideanSpace.single j (1 : ℝ)) ∈ Metric.ball x₀ r) :
    ‖(f (p + hj • (EuclideanSpace.single j (1 : ℝ))) - f p) - hj • g j x₀‖ ≤ η * ‖hj‖ := by
  let φ : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun t => f (p + t • (EuclideanSpace.single j (1 : ℝ))) - t • g j x₀
  have hderivφ :
      ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) hj →
        HasDerivWithinAt φ (g j (p + t • (EuclideanSpace.single j (1 : ℝ))) - g j x₀)
          (segment ℝ (0 : ℝ) hj) t := by
    intro t ht
    have hxBall : p + t • (EuclideanSpace.single j (1 : ℝ)) ∈ Metric.ball x₀ r := hsegBall t ht
    have hxF : p + t • (EuclideanSpace.single j (1 : ℝ)) ∈ F := hballF hxBall
    have houter :
        HasDerivWithinAt
          (fun u : ℝ => f ((p + t • (EuclideanSpace.single j (1 : ℝ))) + u • (EuclideanSpace.single j (1 : ℝ))))
          (g j (p + t • (EuclideanSpace.single j (1 : ℝ))))
          {u : ℝ | (p + t • (EuclideanSpace.single j (1 : ℝ))) + u • (EuclideanSpace.single j (1 : ℝ)) ∈ E}
          0 := hpartialLine _ hxF
    have hinner : HasDerivWithinAt (fun z : ℝ => z - t) 1 (segment ℝ (0 : ℝ) hj) t := by
      simpa [sub_eq_add_neg] using
        (hasDerivWithinAt_id (x := t) (s := segment ℝ (0 : ℝ) hj)).sub_const t
    have hmaps : Set.MapsTo (fun z : ℝ => z - t) (segment ℝ (0 : ℝ) hj)
        {u : ℝ |
          (p + t • (EuclideanSpace.single j (1 : ℝ))) + u • (EuclideanSpace.single j (1 : ℝ)) ∈ E} := by
      intro z hz
      have hzE : p + z • (EuclideanSpace.single j (1 : ℝ)) ∈ E := hsegE z hz
      have hrewrite :
          (p + t • (EuclideanSpace.single j (1 : ℝ))) + (z - t) • (EuclideanSpace.single j (1 : ℝ))
            = p + z • (EuclideanSpace.single j (1 : ℝ)) := by
        calc
          (p + t • (EuclideanSpace.single j (1 : ℝ))) + (z - t) • (EuclideanSpace.single j (1 : ℝ))
              = p + (t • (EuclideanSpace.single j (1 : ℝ))
                  + (z - t) • (EuclideanSpace.single j (1 : ℝ))) := by
                  abel_nf
          _ = p + ((t + (z - t)) • (EuclideanSpace.single j (1 : ℝ))) := by rw [add_smul]
          _ = p + z • (EuclideanSpace.single j (1 : ℝ)) := by ring_nf
      simpa [hrewrite] using hzE
    have hcomp :=
      HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
        (x := t)
        (hl := houter.hasFDerivWithinAt)
        (hf := hinner)
        (hst := hmaps)
        (hy := by ring_nf)
    have hbase :
        HasDerivWithinAt
          (fun z : ℝ => f (p + z • (EuclideanSpace.single j (1 : ℝ))))
          (g j (p + t • (EuclideanSpace.single j (1 : ℝ))))
          (segment ℝ (0 : ℝ) hj)
          t := by
      have hcomp' :
          HasDerivWithinAt
            (((fun u : ℝ =>
                f ((p + t • (EuclideanSpace.single j (1 : ℝ))) +
                    u • (EuclideanSpace.single j (1 : ℝ)))) ∘
                fun z : ℝ => z - t))
            (g j (p + t • (EuclideanSpace.single j (1 : ℝ))))
            (segment ℝ (0 : ℝ) hj)
            t := by
        simpa using hcomp
      convert hcomp' using 1
      funext z
      ext i
      simp [sub_eq_add_neg, add_assoc, add_smul]
    have hsmul :
        HasDerivWithinAt (fun z : ℝ => z • g j x₀) (g j x₀)
          (segment ℝ (0 : ℝ) hj) t := by
      simpa using
        (hasDerivWithinAt_id (x := t) (s := segment ℝ (0 : ℝ) hj)).smul_const (g j x₀)
    have hφ :
        HasDerivWithinAt
          (fun z : ℝ => f (p + z • (EuclideanSpace.single j (1 : ℝ))) - z • g j x₀)
          (g j (p + t • (EuclideanSpace.single j (1 : ℝ))) - g j x₀)
          (segment ℝ (0 : ℝ) hj)
          t := hbase.sub hsmul
    simpa [φ] using hφ
  have hboundDer :
      ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) hj →
        ‖g j (p + t • (EuclideanSpace.single j (1 : ℝ))) - g j x₀‖ ≤ η := by
    intro t ht
    exact hclose _ (hsegBall t ht)
  have hsegment :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ)
      (f' := fun t : ℝ => g j (p + t • (EuclideanSpace.single j (1 : ℝ))) - g j x₀)
      (s := segment ℝ (0 : ℝ) hj)
      (x := (0 : ℝ))
      (y := hj)
      (C := η)
      hderivφ
      hboundDer
      (convex_segment (0 : ℝ) hj)
      (left_mem_segment ℝ (0 : ℝ) hj)
      (right_mem_segment ℝ (0 : ℝ) hj)
  simpa [φ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsegment

/-- A local linear remainder bound implies `HasFDerivWithinAt`. -/
private lemma hasFDerivWithinAt_of_local_remainder_bound
    {n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hbound :
      ∀ ε > 0, ∃ δ > 0,
        ∀ x, x ∈ E → dist x x₀ < δ →
          ‖f x - f x₀ - f' (x - x₀)‖ ≤ ε * ‖x - x₀‖) :
    HasFDerivWithinAt f f' E x₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hbound ε hε
  filter_upwards [inter_mem_nhdsWithin E (Metric.ball_mem_nhds x₀ hδpos)] with x hx
  exact hδ x hx.1 (Metric.mem_ball.mp hx.2)


/-- Let `E ⊆ ℝⁿ`, let `f : ℝⁿ → ℝᵐ` be an ambient extension of a map on `E`,
let `F ⊆ E`, and let `x₀` be an interior point of `F` (equivalently, there is `r > 0` with
`Metric.ball x₀ r ⊆ F`). Assume that for each `j ∈ {1, …, n}` there is a
partial-derivative field `g j` on `F` such that
`ReasLib.HasPartialDerivWithinAt E f x j (g j x)` for every `x ∈ F`, and `g j` is continuous at `x₀`
when restricted to `F`. Then `f` is differentiable at `x₀` within `E`, and its derivative is
the linear map `v ↦ ∑ j, v j • g j x₀`. -/
theorem hasFDerivWithinAt_of_continuous_partials
    {n m : ℕ}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hFE : F ⊆ E)
    (hx₀ : x₀ ∈ interior F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ F → ReasLib.HasPartialDerivWithinAt E f x j (g j x))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) F x₀) :
    ∃ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivWithinAt f f' E x₀ ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          f' v = ∑ j : Fin n, v j • g j x₀ := by
  let f'fun : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ j : Fin n,
      ContinuousLinearMap.smulRight (ContinuousLinearMap.proj j)
        ((EuclideanSpace.equiv (Fin m) ℝ) (g j x₀))
  let f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
      (f'fun.comp ((EuclideanSpace.equiv (Fin n) ℝ) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))
  refine ⟨f', ?_, ?_⟩
  · have hpartialLine :
      ∀ j : Fin n, ∀ x, x ∈ F →
        HasDerivWithinAt
          (fun t : ℝ => f (x + t • (EuclideanSpace.single j (1 : ℝ))))
          (g j x)
          {t : ℝ | x + t • (EuclideanSpace.single j (1 : ℝ)) ∈ E}
          0 := by
      intro j x hx
      exact hasDerivWithinAt_coordinateLine_zero
        (g := g)
        (hpartial := hpartial)
        hx
    have huniformCloseness :
      ∀ ε > 0,
        ∃ r > 0,
          Metric.ball x₀ r ⊆ F ∧
          Metric.ball x₀ r ⊆ E ∧
          ∀ j : Fin n, ∀ x, x ∈ Metric.ball x₀ r → ‖g j x - g j x₀‖ ≤ ε := by
      intro ε hε
      exact exists_ball_uniform_partial_closeness
        (hFE := hFE)
        (hx₀ := hx₀)
        (g := g)
        (hcont := hcont)
        (hε := hε)
    refine hasFDerivWithinAt_of_local_remainder_bound (f' := f') ?_
    intro ε hε
    have hsumStandardBasis :
        ∀ h : EuclideanSpace ℝ (Fin n),
          (∑ j : Fin n, h j • (EuclideanSpace.single j (1 : ℝ))) = h := by
      intro h
      exact sum_smul_euclidean_single_eq (n := n) h
    rcases exists_sum_coord_norm_le (n := n) with
      ⟨C, hCpos, hCbound⟩
    have hcoordBound :
        ∀ h : EuclideanSpace ℝ (Fin n),
          (∑ j : Fin n, ‖h j‖) ≤ C * ‖h‖ :=
      hCbound
    let η : ℝ := ε / (2 * C)
    have hηpos : 0 < η := by
      have htwoCpos : 0 < 2 * C := by positivity
      exact div_pos hε htwoCpos
    rcases huniformCloseness η hηpos with ⟨r, hrpos, hballF, hballE, hclose⟩
    have hη_nonneg : 0 ≤ η := le_of_lt hηpos
    refine ⟨r / C, div_pos hrpos hCpos, ?_⟩
    intro x hxE hxdist
    let h : EuclideanSpace ℝ (Fin n) := x - x₀
    have hnormh : ‖h‖ < r / C := by
      simpa [h, dist_eq_norm] using hxdist
    have hcoordSum : (∑ j : Fin n, ‖h j‖) ≤ C * ‖h‖ := hcoordBound h
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hcoordLt : (∑ j : Fin n, ‖h j‖) < r := by
      have hmul : C * ‖h‖ < C * (r / C) :=
        mul_lt_mul_of_pos_left hnormh hCpos
      have hrewrite : C * (r / C) = r := by
        field_simp [hCne]
      exact lt_of_le_of_lt hcoordSum (by simpa [hrewrite] using hmul)
    have hnormLeCoord : ‖h‖ ≤ ∑ j : Fin n, ‖h j‖ := by
      calc
        ‖h‖ = ‖∑ j : Fin n, h j • (EuclideanSpace.single j (1 : ℝ))‖ := by
              rw [sum_smul_euclidean_single_eq (n := n) h]
        _ ≤ ∑ j : Fin n, ‖h j • (EuclideanSpace.single j (1 : ℝ))‖ :=
              norm_sum_le _ _
        _ = ∑ j : Fin n, ‖h j‖ := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              calc
                ‖h j • (EuclideanSpace.single j (1 : ℝ))‖
                    = ‖h j‖ * ‖(EuclideanSpace.single j (1 : ℝ))‖ := norm_smul _ _
                _ = ‖h j‖ * ‖(1 : ℝ)‖ := by
                      simp [PiLp.norm_single]
                _ = ‖h j‖ := by simp
    have hxBall : x ∈ Metric.ball x₀ r := by
      refine Metric.mem_ball.mpr ?_
      have hdistEq : dist x x₀ = ‖h‖ := by
        simpa [h, dist_eq_norm]
      have hbound : ‖h‖ < r := lt_of_le_of_lt hnormLeCoord hcoordLt
      simpa [hdistEq] using hbound
    have hxF : x ∈ F := hballF hxBall
    have hxE' : x ∈ E := hballE hxBall
    have hxrepr : x₀ + h = x := by
      simp [h, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hf'apply : f' h = ∑ j : Fin n, h j • g j x₀ := by
      simpa [f'fun, f'] using coordinateDerivativeCandidate_apply (g := g) x₀ h
    have hprefix0 : coordinatePrefix x₀ h 0 = x₀ :=
      coordinatePrefix_zero x₀ h
    have hprefixN : coordinatePrefix x₀ h n = x₀ + h :=
      coordinatePrefix_at_top x₀ h
    have hboundToProve :
        ‖f (x₀ + h) - f x₀ - ∑ j : Fin n, h j • g j x₀‖ ≤ ε * ‖h‖ := by
      let p : ℕ → EuclideanSpace ℝ (Fin n) :=
        coordinatePrefix x₀ h
      have hprefixBall :
          ∀ k ≤ n, p k ∈ Metric.ball x₀ r := by
        intro k hk
        refine Metric.mem_ball.mpr ?_
        have hnormSum :
            ‖∑ j : Fin n,
                (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))‖
              ≤ ∑ j : Fin n, ‖(if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))‖ :=
          norm_sum_le _ _
        have hsumLe :
            (∑ j : Fin n, ‖(if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))‖)
              ≤ ∑ j : Fin n, ‖h j‖ := by
          refine Finset.sum_le_sum ?_
          intro j hj
          by_cases hjk : (j : ℕ) < k
          · calc
              ‖(if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))‖
                  = ‖h j • (EuclideanSpace.single j (1 : ℝ))‖ := by simp [hjk]
              _ = ‖h j‖ * ‖(EuclideanSpace.single j (1 : ℝ))‖ := norm_smul _ _
              _ = ‖h j‖ := by
                    simp [PiLp.norm_single]
              _ ≤ ‖h j‖ := le_rfl
          · simp [hjk]
        have hdist :
            dist (p k) x₀
              = ‖∑ j : Fin n,
                  (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))‖ := by
          simp [p, coordinatePrefix, dist_eq_norm, sub_eq_add_neg,
            add_assoc, add_left_comm, add_comm]
        have hlt :
            ‖∑ j : Fin n,
                (if (j : ℕ) < k then h j else 0) • (EuclideanSpace.single j (1 : ℝ))‖ < r :=
          lt_of_le_of_lt (le_trans hnormSum hsumLe) hcoordLt
        simpa [hdist] using hlt
      have hsegmentBall :
          ∀ {k : ℕ} (hk : k < n), ∀ t : ℝ,
            t ∈ segment ℝ (0 : ℝ) (h ⟨k, hk⟩) →
            p k + t • (EuclideanSpace.single (⟨k, hk⟩ : Fin n) (1 : ℝ)) ∈ Metric.ball x₀ r := by
        intro k hk t ht
        let kfin : Fin n := ⟨k, hk⟩
        have hpkBall : p k ∈ Metric.ball x₀ r :=
          hprefixBall k (Nat.le_of_lt hk)
        have hpksuccBall : p (k + 1) ∈ Metric.ball x₀ r :=
          hprefixBall (k + 1) (Nat.succ_le_of_lt hk)
        have hstep : p (k + 1) = p k + h kfin • (EuclideanSpace.single kfin (1 : ℝ)) := by
          simpa [p, kfin] using coordinatePrefix_succ x₀ h hk
        have htVec :
            t • (EuclideanSpace.single kfin (1 : ℝ)) ∈
              segment ℝ (0 : EuclideanSpace ℝ (Fin n))
                (h kfin • (EuclideanSpace.single kfin (1 : ℝ))) := by
          rw [segment_eq_image_lineMap] at ht
          rcases ht with ⟨u, hu, rfl⟩
          rw [segment_eq_image_lineMap]
          refine ⟨u, hu, ?_⟩
          simpa [kfin, AffineMap.lineMap_apply, smul_smul]
        have hmemSegTranslate :
            p k + t • (EuclideanSpace.single kfin (1 : ℝ)) ∈
              segment ℝ (p k + (0 : EuclideanSpace ℝ (Fin n)))
                (p k + h kfin • (EuclideanSpace.single kfin (1 : ℝ))) :=
          (mem_segment_translate ℝ (p k)).2 htVec
        have hmemSeg :
            p k + t • (EuclideanSpace.single kfin (1 : ℝ)) ∈
              segment ℝ (p k) (p (k + 1)) := by
          simpa [hstep] using hmemSegTranslate
        exact (Convex.segment_subset (convex_ball x₀ r) hpkBall hpksuccBall) hmemSeg
      have hstepBound :
          ∀ {k : ℕ} (hk : k < n),
            ‖(f (p (k + 1)) - f (p k)) - h ⟨k, hk⟩ • g ⟨k, hk⟩ x₀‖
              ≤ η * ‖h ⟨k, hk⟩‖ := by
        intro k hk
        let kfin : Fin n := ⟨k, hk⟩
        have hpkF : p k ∈ F := hballF (hprefixBall k (Nat.le_of_lt hk))
        have hsegE :
            ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) (h kfin) →
              p k + t • (EuclideanSpace.single kfin (1 : ℝ)) ∈ E := by
          intro t ht
          exact hballE (hsegmentBall hk t ht)
        have hsegBall :
            ∀ t : ℝ, t ∈ segment ℝ (0 : ℝ) (h kfin) →
              p k + t • (EuclideanSpace.single kfin (1 : ℝ)) ∈ Metric.ball x₀ r := by
          intro t ht
          exact hsegmentBall hk t ht
        have hstepRaw :=
          norm_coordinateSegment_remainder_le
            (g := g)
            (x₀ := x₀)
            (p := p k)
            (j := kfin)
            (hj := h kfin)
            (η := η)
            (r := r)
            (hpartialLine := fun x hx => hpartialLine kfin x hx)
            (hballF := hballF)
            (hclose := fun x hx => hclose kfin x hx)
            (hsegE := hsegE)
            (hsegBall := hsegBall)
        have hstepEq : p (k + 1) = p k + h kfin • (EuclideanSpace.single kfin (1 : ℝ)) := by
          simpa [p, kfin] using coordinatePrefix_succ x₀ h hk
        simpa [hstepEq, kfin] using hstepRaw
      have hsumSucc :
          ∀ {k : ℕ} (hk : k < n),
            (∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • g j x₀)
              = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀)
                + h ⟨k, hk⟩ • g ⟨k, hk⟩ x₀ := by
        intro k hk
        let kfin : Fin n := ⟨k, hk⟩
        have hcoeff :
            ∀ j : Fin n,
              (if (j : ℕ) < k + 1 then h j else 0)
                = (if (j : ℕ) < k then h j else 0) + (if j = kfin then h j else 0) := by
          intro j
          by_cases hjk : (j : ℕ) < k
          · have hjne : j ≠ kfin := by
              intro hEq
              have : (k : ℕ) < k := by simpa [kfin, hEq] using hjk
              exact (Nat.lt_irrefl k) this
            simp [hjk, Nat.lt_trans hjk (Nat.lt_succ_self k), hjne]
          · by_cases hjeq : j = kfin
            · subst hjeq
              simp [kfin, hk, hjk, Nat.lt_irrefl]
            · have hjneNat : (j : ℕ) ≠ k := by
                intro hEqNat
                apply hjeq
                exact Fin.ext hEqNat
              have hnotLtSucc : ¬ (j : ℕ) < k + 1 := by
                intro hlt
                have hle : (j : ℕ) ≤ k := Nat.le_of_lt_succ hlt
                rcases lt_or_eq_of_le hle with hlt' | hEqNat
                · exact hjk hlt'
                · exact hjneNat hEqNat
              simp [hjk, hjeq, hnotLtSucc]
        have hsumSplit :
            (∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • g j x₀)
              = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀)
                + ∑ j : Fin n, (if j = kfin then h j else 0) • g j x₀ := by
          calc
            (∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • g j x₀)
                = ∑ j : Fin n,
                    ((if (j : ℕ) < k then h j else 0) + (if j = kfin then h j else 0)) • g j x₀ := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    rw [hcoeff j]
            _ = ∑ j : Fin n,
                  ((if (j : ℕ) < k then h j else 0) • g j x₀
                    + (if j = kfin then h j else 0) • g j x₀) := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    rw [add_smul]
            _ = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀)
                  + ∑ j : Fin n, (if j = kfin then h j else 0) • g j x₀ := by
                    simp [Finset.sum_add_distrib]
        have hsingle :
            (∑ j : Fin n, (if j = kfin then h j else 0) • g j x₀)
              = h kfin • g kfin x₀ := by
          classical
          simpa using
            (Fintype.sum_eq_single kfin
              (fun j hj => by simp [hj])
              (by simp))
        calc
          (∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • g j x₀)
              = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀)
                + ∑ j : Fin n, (if j = kfin then h j else 0) • g j x₀ := hsumSplit
          _ = (∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀)
                + h kfin • g kfin x₀ := by rw [hsingle]
      let u : ℕ → EuclideanSpace ℝ (Fin m) :=
        fun k => f (p k) - ∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀
      have huStep :
          ∀ {k : ℕ} (hk : k < n),
            u (k + 1) - u k
              = (f (p (k + 1)) - f (p k)) - h ⟨k, hk⟩ • g ⟨k, hk⟩ x₀ := by
        intro k hk
        change (f (p (k + 1)) - ∑ j : Fin n, (if (j : ℕ) < k + 1 then h j else 0) • g j x₀)
              - (f (p k) - ∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • g j x₀)
            = (f (p (k + 1)) - f (p k)) - h ⟨k, hk⟩ • g ⟨k, hk⟩ x₀
        rw [hsumSucc hk]
        abel_nf
      have hsumNormLe :
          (∑ i ∈ Finset.range n, ‖u (i + 1) - u i‖)
            ≤ ∑ i ∈ Finset.range n, (if hi : i < n then η * ‖h ⟨i, hi⟩‖ else 0) := by
        refine Finset.sum_le_sum ?_
        intro i hiRange
        have hi : i < n := Finset.mem_range.mp hiRange
        have hstepNorm : ‖u (i + 1) - u i‖ ≤ η * ‖h ⟨i, hi⟩‖ := by
          simpa [huStep hi] using hstepBound (k := i) hi
        simpa [hi] using hstepNorm
      have hrangeEtaEq :
          (∑ i ∈ Finset.range n, (if hi : i < n then η * ‖h ⟨i, hi⟩‖ else 0))
            = η * ∑ j : Fin n, ‖h j‖ := by
        have hsum :=
          (Fin.sum_univ_eq_sum_range
            (f := fun i : ℕ => if hi : i < n then η * ‖h ⟨i, hi⟩‖ else 0)
            (n := n))
        have hleft :
            (∑ i : Fin n, (if hi : (i : ℕ) < n then η * ‖h ⟨(i : ℕ), hi⟩‖ else 0))
              = η * ∑ j : Fin n, ‖h j‖ := by
          calc
            (∑ i : Fin n, (if hi : (i : ℕ) < n then η * ‖h ⟨(i : ℕ), hi⟩‖ else 0))
                = ∑ i : Fin n, η * ‖h i‖ := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    simp [Fin.is_lt i]
            _ = η * ∑ j : Fin n, ‖h j‖ := by
                  rw [Finset.mul_sum]
        exact Eq.trans hsum.symm hleft
      have hsumNormLe' :
          (∑ i ∈ Finset.range n, ‖u (i + 1) - u i‖) ≤ η * ∑ j : Fin n, ‖h j‖ := by
        exact le_trans hsumNormLe (le_of_eq hrangeEtaEq)
      have huDiffBound :
          ‖u n - u 0‖ ≤ η * ∑ j : Fin n, ‖h j‖ := by
        have htel :
            (∑ i ∈ Finset.range n, (u (i + 1) - u i)) = u n - u 0 :=
          Finset.sum_range_sub u n
        calc
          ‖u n - u 0‖ = ‖∑ i ∈ Finset.range n, (u (i + 1) - u i)‖ := by
                          rw [← htel]
          _ ≤ ∑ i ∈ Finset.range n, ‖u (i + 1) - u i‖ := norm_sum_le _ _
          _ ≤ η * ∑ j : Fin n, ‖h j‖ := hsumNormLe'
      have hu0 : u 0 = f x₀ := by
        simp [u, p, hprefix0]
      have huN : u n = f (x₀ + h) - ∑ j : Fin n, h j • g j x₀ := by
        simp [u, p, hprefixN, Fin.is_lt]
      have hpathBound :
          ‖f (x₀ + h) - f x₀ - ∑ j : Fin n, h j • g j x₀‖
            ≤ η * ∑ j : Fin n, ‖h j‖ := by
        have htargetEq :
            f (x₀ + h) - f x₀ - ∑ j : Fin n, h j • g j x₀ = u n - u 0 := by
          rw [huN, hu0]
          abel_nf
        calc
          ‖f (x₀ + h) - f x₀ - ∑ j : Fin n, h j • g j x₀‖ = ‖u n - u 0‖ := by
                rw [htargetEq]
          _ ≤ η * ∑ j : Fin n, ‖h j‖ := huDiffBound
      have hηToEps :
          η * (∑ j : Fin n, ‖h j‖) ≤ ε * ‖h‖ := by
        simpa [η] using
          (scaled_sum_coord_norm_le
            (n := n)
            (C := C)
            (ε := ε)
            hCpos
            hε
            hcoordBound
            h)
      exact le_trans hpathBound hηToEps
    have htarget : ‖f x - f x₀ - f' (x - x₀)‖ ≤ ε * ‖x - x₀‖ := by
      have hsub : x - x₀ = h := by simp [h]
      calc
        ‖f x - f x₀ - f' (x - x₀)‖
            = ‖f (x₀ + h) - f x₀ - f' h‖ := by
                simp [hxrepr, hsub]
        _ = ‖f (x₀ + h) - f x₀ - ∑ j : Fin n, h j • g j x₀‖ := by
              rw [hf'apply]
        _ ≤ ε * ‖h‖ := hboundToProve
        _ = ε * ‖x - x₀‖ := by simp [h]
    exact htarget
  · intro v
    simpa [f'fun, f'] using coordinateDerivativeCandidate_apply (g := g) x₀ v

/-- Let `x₀` be interior to both `F` and `U`, with `U ⊆ F`. Suppose each
`g j` gives the `j`-th partial derivative of `f` within `F` at every point of `U`
and is continuous at `x₀` within `U`. For every direction `v`, the directional
difference quotient tends to `∑ j, v j • g j x₀` along nonzero times with
`x₀ + t • v ∈ F`. When the output dimension is one, the quotient in each output
coordinate tends to the dot product of `v` with the partials in that coordinate. -/
theorem tendsto_directionalQuotientWithin_of_continuous_partials
    {n m : ℕ}
    {F U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀F : x₀ ∈ interior F)
    (hx₀U : x₀ ∈ interior U)
    (hUF : U ⊆ F)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hpartial : ∀ j : Fin n, ∀ x, x ∈ U → HasPartialDerivWithinAt F f x j (g j x))
    (hcont : ∀ j : Fin n, ContinuousWithinAt (g j) U x₀)
    (v : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ F})
      (𝓝 (∑ j : Fin n, v j • g j x₀)) ∧
      (m = 1 →
        ∀ i : Fin m,
          Filter.Tendsto
            (fun t : ℝ => (t⁻¹ • (f (x₀ + t • v) - f x₀)) i)
            (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ F})
            (𝓝 (dotProduct v (fun j : Fin n => (g j x₀) i)))) := by
  obtain ⟨f', hfd, hf'⟩ := hasFDerivWithinAt_of_continuous_partials hUF hx₀U g hpartial hcont
  have hlim :
      Filter.Tendsto
        (fun t : ℝ => t⁻¹ • (f (x₀ + t • v) - f x₀))
        (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0 ∧ x₀ + t • v ∈ F})
        (𝓝 (∑ j : Fin n, v j • g j x₀)) := by
    rw [← hf' v]
    exact hfd.tendsto_directionalQuotientWithin_punctured hx₀F
  refine ⟨hlim, ?_⟩
  intro _ i
  simpa [dotProduct] using EuclideanSpace.tendsto_iff_coordinates.mp hlim i

end ReasLib
