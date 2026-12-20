/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Function

/-!
# Convexity of fixed-parameter sections

A joint Jensen inequality for an extended-real-valued bifunction
implies convexity of the real-height epigraph of every fixed-parameter
section. Applying the joint inequality to two points with the same
parameter preserves that parameter under convex combination and gives
the section inequality.

The module also defines fiberwise convexity through these epigraphs. A jointly proper
convex bifunction gives a globally proper bifunction with convex decision slices.
Global properness requires a finite value somewhere on the product, while the
effective parameter domain may be a proper subset of the parameter space.

A jointly convex real-height epigraph restricts to each decision slice by affine
preimage. Inversion swaps the variables and negates the values, giving a
fiberwise proper convex bundle for the inverse of a closed proper concave
bifunction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 38, for the
  fiberwise proper convex bifunction framework.
-/

@[expose] public section

namespace Bifunction

/-- A bifunction with a joint Jensen inequality for nonnegative coefficients summing
to one has a convex real-height epigraph in every fixed-parameter section. -/
theorem isConvexFunction_section_of_jensen {U X : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (F : U → X → EReal)
    (hF : ∀ (p q : U × X) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      Function.uncurry F (a • p + b • q) ≤
        (a : EReal) * Function.uncurry F p + (b : EReal) * Function.uncurry F q)
    (u : U) : is_convex_function (F u) := by
  change Convex ℝ (realEpigraph (F u))
  apply (ERealFunction.convex_epigraph_iff_jensen_on_dom (F u)).2
  intro x y _ _ a ha ha_lt
  have hab : a + (1 - a) = 1 := add_sub_cancel a 1
  have hu : a • u + (1 - a) • u = u := by
    rw [← add_smul, hab, one_smul]
  have h := hF (u, x) (u, y) a (1 - a) ha.le (sub_nonneg.mpr ha_lt.le) hab
  change F (a • u + (1 - a) • u) (a • x + (1 - a) • y) ≤
    (a : EReal) * F u x + ((1 - a : ℝ) : EReal) * F u y at h
  rwa [hu] at h

end Bifunction

/-- The epigraph of an `EReal`-valued function `f : X → EReal`, viewed as a subset of `X × ℝ`:
`(x, r)` lies in the epigraph when `f x ≤ r` (with `r` coerced to `EReal`). -/
def ERealEpigraph {X : Type*} (f : X → EReal) : Set (X × ℝ) :=
  realEpigraph f

/-- A point of a real-height epigraph is characterized by its function value and height,
also when the point is given as a single pair. -/
@[simp] theorem mem_realEpigraph_iff {X : Type*} {f : X → EReal} {p : X × ℝ} :
    p ∈ realEpigraph f ↔ f p.1 ≤ (p.2 : EReal) :=
  Iff.rfl

/-- An extended-real function is convex when its real-height epigraph in `X × ℝ` is convex. -/
def IsERealConvex {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : X → EReal) : Prop :=
  Convex ℝ (ERealEpigraph f)

/-- A globally proper bifunction whose decision slices have convex real-height epigraphs.
The parameter domain can be a proper subset of the parameter space. -/
structure FiberwiseProperConvexBifunction (m n : Nat) : Type where
  /-- The underlying `EReal`-valued bifunction. -/
  toFun : (Fin m → ℝ) → (Fin n → ℝ) → EReal
  /-- Global properness: `F` never takes the value `-∞` and is not identically `+∞`. -/
  proper : (∀ u x, toFun u x ≠ ⊥) ∧ ∃ u x, toFun u x ≠ ⊤
  /-- Convexity in the `x`-variable for each fixed `u`. -/
  convex : ∀ u, IsERealConvex (toFun u)

/-- Every slice of the bifunction at a fixed parameter has a convex real-height epigraph. -/
def IsFiberwiseConvexBifunction {U X : Type*} [AddCommMonoid X] [Module ℝ X] (F : U → X → EReal) : Prop :=
  ∀ u, IsERealConvex (F u)

/-- A jointly proper convex bifunction, viewed as a globally proper function with convex
decision slices. -/
def FiberwiseProperConvexBifunction.ofProperConvexBifunction {n m : ℕ}
    (F : (Fin n → ℝ) → (Fin m → ℝ) → EReal)
    (hF : ProperConvexBifunction F) : FiberwiseProperConvexBifunction n m :=
  {
    toFun := F
    proper := by
      constructor
      · intro u x
        simpa [bifunctionGraphFunction] using hF.2.1.1 (Fin.append u x)
      · rcases hF.2.1.2 with ⟨z, hz⟩
        refine ⟨(fun i => z (Fin.castAdd m i)), (fun j => z (Fin.natAdd n j)), ?_⟩
        simpa [bifunctionGraphFunction] using hz
    convex := by
      intro u
      rw [IsERealConvex]
      intro p hp q hq a b ha hb hab
      have hp' :
          (Fin.append u p.1, p.2) ∈ epigraph (Set.univ : Set (Fin (n + m) → ℝ))
            (bifunctionGraphFunction F) := by
        exact ⟨(by simp : Fin.append u p.1 ∈ (Set.univ : Set (Fin (n + m) → ℝ))),
          by simpa [ERealEpigraph, realEpigraph, bifunctionGraphFunction] using hp⟩
      have hq' :
          (Fin.append u q.1, q.2) ∈ epigraph (Set.univ : Set (Fin (n + m) → ℝ))
            (bifunctionGraphFunction F) := by
        exact ⟨(by simp : Fin.append u q.1 ∈ (Set.univ : Set (Fin (n + m) → ℝ))),
          by simpa [ERealEpigraph, realEpigraph, bifunctionGraphFunction] using hq⟩
      have hcomb := hF.1 hp' hq' ha hb hab
      rcases hcomb with ⟨-, hcomb⟩
      simp only [Prod.smul_mk, Prod.mk_add_mk, bifunctionGraphFunction, Pi.add_apply,
        Pi.smul_apply, Fin.append_left, Fin.append_right, smul_eq_mul] at hcomb
      have hu : (fun i => a * u i + b * u i) = u := by
        ext i
        simp [← add_mul, hab]
      rw [hu] at hcomb
      change F u (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
      rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
      exact hcomb
  }

namespace Bifunction

/-- A convex real-height epigraph of a bifunction restricts to a convex epigraph in
every section with the first variable fixed. -/
theorem isERealConvex_section_of_epigraphConvex
    {m n : Nat} (H : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hH : Convex ℝ (realEpigraph (Function.uncurry H))) (u : Fin m → ℝ) :
    IsERealConvex (H u) := by
  -- Freeze the first bifunction variable by pulling the global epigraph back along the affine
  -- embedding `(x, t) ↦ ((u, x), t)`.
  rw [IsERealConvex]
  let φ : ((Fin n → ℝ) × ℝ) →ᵃ[ℝ] (((Fin m → ℝ) × (Fin n → ℝ)) × ℝ) :=
    { toFun := fun p => ((u, p.1), p.2)
      linear :=
        { toFun := fun p => ((0, p.1), p.2)
          map_add' := by
            intro p q
            ext <;> simp
          map_smul' := by
            intro a p
            ext <;> simp }
      map_vadd' := by
        intro p q
        ext <;> simp [vadd_eq_add] }
  have hpre : ERealEpigraph (H u) = φ ⁻¹' realEpigraph (Function.uncurry H) := rfl
  -- Convexity is stable under affine preimages, so the slice inherits the ambient epigraph
  -- convexity.
  rw [hpre]
  exact Convex.affine_preimage φ hH

/-- If the inverse bifunction is jointly proper convex, each section of the inverse
at a fixed first coordinate has a convex real-height epigraph. -/
theorem inverse_section_convex_of_properConvex
    {m n : Nat} (K : (Fin n → ℝ) → (Fin m → ℝ) → EReal)
    (hInverseProperConvex :
      ProperConvexBifunction (m := m) (n := n) (bifunctionInverse K)) :
    ∀ u : Fin m → ℝ, IsERealConvex (bifunctionInverse K u) := by
  exact (FiberwiseProperConvexBifunction.ofProperConvexBifunction
    (bifunctionInverse K) hInverseProperConvex).convex

/-- The inverse of a closed proper concave bifunction admits a fiberwise proper
convex bundle with the same underlying function and a proper convex graph. -/
theorem exists_fiberwiseProperConvex_inverse
    {m n : Nat} (K : (Fin n → ℝ) → (Fin m → ℝ) → EReal)
    (_hK_closed : ClosedConcaveBifunction (m := n) (n := m) K)
    (hK_proper : ProperConcaveBifunction (m := n) (n := m) K) :
    ∃ H : FiberwiseProperConvexBifunction m n,
      H.toFun = bifunctionInverse K ∧ ProperConvexBifunction H.toFun := by
  have hInverse := properConvex_inverse_of_properConcave K hK_proper
  exact ⟨FiberwiseProperConvexBifunction.ofProperConvexBifunction
    (bifunctionInverse K) hInverse, rfl, hInverse⟩

end Bifunction
