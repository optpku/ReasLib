/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.Bifunction.Adjoint
import ReasLib.Analysis.Convex.LinearImage

/-!
# Convex and concave programs in coordinates

The graph function combines parameter and decision coordinates into a
single vector to express joint convexity and concavity. The associated
programs take the infimum or supremum over the decision coordinates at
each parameter. The coordinate adjoints use the corresponding extrema
over both blocks with signed dot-product terms.

The perturbation function of a concave program is concave. Its effective
domain consists precisely of the parameters with a section value above
negative infinity.
-/

@[expose] public section

open scoped Matrix

/-- The graph function on concatenated parameter and decision coordinates. -/
def bifunctionGraphFunction {m n : ℕ} (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin (m + n) → ℝ) → EReal :=
  fun z => G (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j))

/-- Joint concavity on the concatenated parameter and decision coordinates. -/
def ConcaveBifunction {m n : ℕ} (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunction (n := m + n) fun z => -bifunctionGraphFunction G z

/-- Joint convexity on the concatenated parameter and decision coordinates. -/
def ConvexBifunction {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunction (n := m + n) (bifunctionGraphFunction F)

/-- Parameters whose concave section has a value strictly above negative infinity. -/
def concaveBifunctionDomain {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    Set (Fin m → ℝ) :=
  {u | ∃ x : Fin n → ℝ, (⊥ : EReal) < G.1 u x}

/-- The optimal value of each parameter section of a concave program. -/
noncomputable def concaveProgramAssociatedWith {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    (Fin m → ℝ) → EReal :=
  fun u => sSup (Set.range fun x : Fin n → ℝ => G.1 u x)

/-- The perturbation value as a function of the parameter. -/
noncomputable abbrev perturbationFunctionOfConcaveProgram {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    (Fin m → ℝ) → EReal :=
  concaveProgramAssociatedWith G

/-- The infimum over the decision variables at each parameter of a convex program. -/
noncomputable def convexProgramAssociatedWith {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → EReal :=
  fun u => sInf (Set.range fun x : Fin n → ℝ => F u x)

/-- The convex bifunction adjoint evaluated in coordinates. -/
noncomputable def adjointOfConvexBifunction {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    (Fin n → ℝ) → (Fin m → ℝ) → EReal :=
  fun xStar uStar =>
    sInf (Set.range fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      F.1 p.1 p.2 - (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) + (((p.1 ⬝ᵥ uStar : ℝ) : EReal)))

/-- The adjoint `G*` of a concave bifunction `G` with parameter space `ℝ^m` and decision
space `ℝ^n` is the
bifunction on dual variables `x* ∈ ℝ^n` and `u* ∈ ℝ^m` given by
`G*(x*, u*) = sup_{u ∈ ℝ^m, x ∈ ℝ^n} (G(u, x) - ⟪x, x*⟫ + ⟪u, u*⟫)`. Equivalently, for each
`x*`, the slice `G* x*` is the function `u* ↦ sup_{u, x} (G(u, x) - ⟪x, x*⟫ + ⟪u, u*⟫)`. -/
noncomputable def adjointOfConcaveBifunction {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    (Fin n → ℝ) → (Fin m → ℝ) → EReal :=
  fun xStar uStar =>
    sSup (Set.range fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      G.1 p.1 p.2 - (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) + (((p.1 ⬝ᵥ uStar : ℝ) : EReal)))

/-- The perturbation family of the convex program dual to the concave program associated with
`G`, obtained by passing to the concave adjoint bifunction `G*`. -/
noncomputable abbrev dualPerturbationFunctionOfConcaveProgram {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    (Fin n → ℝ) → EReal :=
  convexProgramAssociatedWith (adjointOfConcaveBifunction G)

namespace Bifunction

/-- The values of the negated graph function on the prefix projection fiber over `u`
are exactly the range of the negated slice `x ↦ -G(u, x)`. -/
private lemma negGraphProjectionFiber_eq_range {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G})
    (u : Fin m → ℝ) :
    {z : EReal | ∃ w : Fin (m + n) → ℝ,
      projectionLinearMap (Nat.le_add_right m n) w = u ∧ z = -bifunctionGraphFunction G.1 w} =
      Set.range (fun x : Fin n → ℝ => -G.1 u x) := by
  ext z
  constructor
  · intro hz
    -- Recover the last `n` coordinates of a fiber point and then rebuild the original vector.
    rcases hz with ⟨w, hwproj, rfl⟩
    refine ⟨fun j => w (Fin.natAdd m j), ?_⟩
    have hwproj' := (projectionLinearMap_eq_iff (hmn := Nat.le_add_right m n) w u).1 hwproj
    have hw_eq : w = Fin.append u (fun j => w (Fin.natAdd m j)) := by
      funext i
      cases Nat.lt_or_ge i.1 m with
      | inl hi =>
          let j : Fin m := ⟨i.1, hi⟩
          have hj : j.castAdd n = i := Fin.ext rfl
          rw [← hj, Fin.append_left]
          exact hwproj' j
      | inr hi =>
          let j : Fin n := ⟨i.1 - m, by omega⟩
          have hj : Fin.natAdd m j = i := by
            ext
            simp [j]
            omega
          have hji : w (Fin.natAdd m j) = w i := congrArg w hj
          simp [Fin.append, Fin.addCases, hi, hj] at hji ⊢
    rw [hw_eq]
    simp [bifunctionGraphFunction]
  · intro hz
    -- Conversely, append the fixed `u`-coordinates to any slice point `x`.
    rcases hz with ⟨x, rfl⟩
    refine ⟨Fin.append u x, ?_, ?_⟩
    · refine (projectionLinearMap_eq_iff (hmn := Nat.le_add_right m n) _ _).2 ?_
      intro i
      change Fin.append u x ⟨↑i, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = u i
      simp [Fin.append, Fin.addCases]
    · simp [bifunctionGraphFunction]

/-- The negative of the concave perturbation value is the infimum of the negated graph
function along the prefix projection fiber. -/
private lemma negPerturbation_eq_projectionFiberInfimum {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G})
    (u : Fin m → ℝ) :
    -perturbationFunctionOfConcaveProgram G u =
      sInf { z : EReal | ∃ w : Fin (m + n) → ℝ,
        projectionLinearMap (Nat.le_add_right m n) w = u ∧ z = -bifunctionGraphFunction G.1 w } := by
  -- First negate the slice supremum into an infimum over the negated slice values.
  calc
    -perturbationFunctionOfConcaveProgram G u =
        sInf (Set.range fun x : Fin n → ℝ => -G.1 u x) := by
          change -(sSup (Set.range fun x : Fin n → ℝ => G.1 u x)) = _
          rw [sSup_range, sInf_range]
          exact EReal.negOrderIso.map_iSup (fun x : Fin n → ℝ => G.1 u x)
    -- Then identify the negated slice range with the projection fiber.
    _ = sInf { z : EReal | ∃ w : Fin (m + n) → ℝ,
          projectionLinearMap (Nat.le_add_right m n) w = u ∧ z = -bifunctionGraphFunction G.1 w } := by
        congr 1
        exact (negGraphProjectionFiber_eq_range (G := G) u).symm

/-- The negative of the section supremum of a jointly concave coordinate bifunction is
convex, by taking the infimum of the negated graph function along projection fibers. -/
private lemma convex_negPerturbation {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    ConvexFunction (n := m) (fun u => -perturbationFunctionOfConcaveProgram G u) := by
  -- Apply convexity of linear fiber infima to the negated graph function.
  have hconvOn :
      ConvexFunctionOn (S := (Set.univ : Set (Fin m → ℝ)))
        (fun u =>
          sInf { z : EReal | ∃ w : Fin (m + n) → ℝ,
            projectionLinearMap (Nat.le_add_right m n) w = u ∧ z = -bifunctionGraphFunction G.1 w }) := by
    simpa using
      (convexFunctionOn_inf_fiber_linearMap
        (A := projectionLinearMap (Nat.le_add_right m n))
        (h := fun w : Fin (m + n) → ℝ => -bifunctionGraphFunction G.1 w)
        G.2)
  -- Rewrite the fiber-inf function back into the perturbation function.
  have hfun :
      (fun u : Fin m → ℝ =>
        sInf { z : EReal | ∃ w : Fin (m + n) → ℝ,
          projectionLinearMap (Nat.le_add_right m n) w = u ∧ z = -bifunctionGraphFunction G.1 w }) =
      (fun u : Fin m → ℝ => -perturbationFunctionOfConcaveProgram G u) := by
    funext u
    symm
    exact negPerturbation_eq_projectionFiberInfimum (G := G) u
  simpa [ConvexFunction, hfun] using hconvOn

/-- The concave perturbation value at `u` is strictly above negative infinity exactly
when some value of the slice `G u` is strictly above negative infinity. -/
theorem bot_lt_concavePerturbation_iff {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G})
    (u : Fin m → ℝ) :
    ((⊥ : EReal) < perturbationFunctionOfConcaveProgram G u) ↔
      ∃ x : Fin n → ℝ, (⊥ : EReal) < G.1 u x := by
  constructor
  · intro hu
    -- Unfold `⊥ < sSup` into the existence of a slice value strictly above `⊥`.
    rcases (lt_sSup_iff).1 hu with ⟨z, hzmem, hlt⟩
    rcases hzmem with ⟨x, rfl⟩
    exact ⟨x, hlt⟩
  · intro hu
    -- Any witness in the slice gives a lower bound for the supremum defining the perturbation.
    rcases hu with ⟨x, hx⟩
    exact lt_of_lt_of_le hx (le_sSup ⟨x, rfl⟩)

end Bifunction

/-- If `G` is a concave bifunction with parameter space `ℝ^m` and decision space `ℝ^n`, its perturbation
function `u ↦ sup_{x ∈ ℝ^n} G(u, x)` is a concave extended-real-valued function on `ℝ^m`.
Moreover, the effective domain of this perturbation function is exactly `dom G`, i.e.
`dom (sup G) = dom G`. -/
theorem perturbationFunction_concave_and_effectiveDomain_eq_bifunctionDomain {m n : ℕ}
    (G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConcaveBifunction G}) :
    ConvexFunction (n := m) (fun u => -perturbationFunctionOfConcaveProgram G u) ∧
      {u | (⊥ : EReal) < perturbationFunctionOfConcaveProgram G u} =
        concaveBifunctionDomain G := by
  constructor
  · -- The first claim is the convexity of the negated perturbation function.
    exact Bifunction.convex_negPerturbation G
  · -- The effective domains agree because both are characterized by a slice value above `⊥`.
    ext u
    simp [concaveBifunctionDomain, Bifunction.bot_lt_concavePerturbation_iff]
