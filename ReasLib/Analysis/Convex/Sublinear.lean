/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.SMul

/-!
# Sublinear functions

Sublinearity combines positive homogeneity with subadditivity. Real-valued
sublinear functions on real modules are convex and are locally Lipschitz in
finite-dimensional normed spaces. On real coordinate spaces their unit
sublevels are closed and convex, with the origin in the interior.

A linear functional dominated by a sum of two sublinear functions splits into
functionals dominated by the respective summands. For extended-real functions,
the module defines sublinearity using subadditivity on the effective domain.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 6.2.1.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 10.
-/

@[expose] public section

universe u

open scoped Pointwise Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Function

variable {E : Type*}

/-- A real-valued map is subadditive when its value on a sum is bounded by the sum of its values.
For maps on `Fin n → ℝ`, this is the usual subadditivity condition on `ℝ^n`. -/
def Subadditive [Add E] (g : E → ℝ) : Prop :=
  ∀ x y : E, g (x + y) ≤ g x + g y

namespace Subadditive

section Zero

variable [AddZeroClass E] {g : E → ℝ}

/-- A subadditive real-valued map takes a nonnegative value at the origin. -/
theorem map_zero_nonneg (hg : g.Subadditive) : 0 ≤ g 0 := by
  have h : g 0 ≤ g 0 + g 0 := by
    simpa using hg (0 : E) 0
  have h' := add_le_add_left h (-g 0)
  simpa [add_assoc, add_left_comm, add_comm] using h'

end Zero

variable [Add E] {f g : E → ℝ}

/-- The pointwise maximum of two subadditive real-valued maps is subadditive. -/
theorem max (hf : f.Subadditive) (hg : g.Subadditive) :
    (fun x ↦ max (f x) (g x)).Subadditive := by
  intro u v
  refine max_le ?_ ?_
  · calc
      f (u + v) ≤ f u + f v := hf u v
      _ ≤ Max.max (f u) (g u) + Max.max (f v) (g v) :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      g (u + v) ≤ g u + g v := hg u v
      _ ≤ Max.max (f u) (g u) + Max.max (f v) (g v) :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- If a strictly positive weighted sum of two subadditive functions is additive at a pair,
then each function is additive at that pair. -/
theorem add_eq_of_pos_combo (hf : f.Subadditive) (hg : g.Subadditive)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : E}
    (h : (a * f x + b * g x) + (a * f y + b * g y) =
      a * f (x + y) + b * g (x + y)) :
    f x + f y = f (x + y) ∧ g x + g y = g (x + y) := by
  have hf_le := hf x y
  have hg_le := hg x y
  have hf_scaled := mul_le_mul_of_nonneg_left hf_le ha.le
  have hg_scaled := mul_le_mul_of_nonneg_left hg_le hb.le
  have hf_eq : a * (f x + f y) = a * f (x + y) := by
    linarith only [h, hf_scaled, hg_scaled]
  have hg_eq : b * (g x + g y) = b * g (x + y) := by
    linarith only [h, hf_scaled, hg_scaled]
  exact ⟨mul_left_cancel₀ ha.ne' hf_eq, mul_left_cancel₀ hb.ne' hg_eq⟩

end Subadditive

/-- A real-valued map is positively homogeneous when positive scalar multiplication scales its values:
`g (c • x) = c * g x` for every positive real scalar `c`. For maps on `Fin n → ℝ`, this is
positive homogeneity on `ℝ^n`. -/
def PositivelyHomogeneous [SMul ℝ E] (g : E → ℝ) : Prop :=
  ∀ (x : E) (c : ℝ), 0 < c → g (c • x) = c * g x

/-- A sublinear map is both subadditive and positively homogeneous. -/
@[mk_iff sublinear_iff]
class Sublinear [Add E] [SMul ℝ E] (g : E → ℝ) : Prop where
  subadditive : g.Subadditive
  positivelyHomogeneous : g.PositivelyHomogeneous

section Zero

variable [Zero E] {g : E → ℝ}

/-- Positive homogeneity forces the value at the origin to vanish. -/
theorem PositivelyHomogeneous.map_zero [SMulZeroClass ℝ E]
    (hg : g.PositivelyHomogeneous) : g 0 = 0 := by
  have h : g 0 = 2 * g 0 := by
    simpa using hg (0 : E) 2 zero_lt_two
  have h' : 0 = g 0 := by
    have hsub := congrArg (fun t ↦ t - g 0) h
    simpa [two_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
  exact h'.symm

/-- Positive homogeneity extends to the zero scalar. -/
theorem PositivelyHomogeneous.smul_nonneg [SMulWithZero ℝ E]
    (hg : g.PositivelyHomogeneous) (x : E) (c : ℝ) (hc : 0 ≤ c) :
    g (c • x) = c * g x := by
  rcases lt_or_eq_of_le hc with hc_pos | rfl
  · exact hg x c hc_pos
  · simp [hg.map_zero]

end Zero

namespace Sublinear

section Zero

variable [Add E] [Zero E] {g : E → ℝ}

/-- A sublinear real-valued map sends the origin to zero. -/
theorem map_zero [SMulZeroClass ℝ E] (hg : g.Sublinear) : g 0 = 0 :=
  hg.positivelyHomogeneous.map_zero

/-- A sublinear real-valued map satisfies homogeneity for nonnegative scalars. -/
theorem smul_nonneg [SMulWithZero ℝ E] (hg : g.Sublinear) (x : E) (c : ℝ) (hc : 0 ≤ c) :
    g (c • x) = c * g x :=
  hg.positivelyHomogeneous.smul_nonneg x c hc

end Zero

section Module

variable [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}

/-- Every sublinear function on a real module is convex on the whole space. Specializing to
`Fin n → ℝ` recovers convexity on `ℝ^n`. -/
theorem convexOn_univ (hg : g.Sublinear) : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  calc
    g (a • x + b • y) ≤ g (a • x) + g (b • y) := hg.subadditive _ _
    _ = a • g x + b • g y := by
      simp only [smul_eq_mul]
      rw [hg.positivelyHomogeneous.smul_nonneg x a ha, hg.positivelyHomogeneous.smul_nonneg y b hb]

end Module

section Continuous

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → ℝ}

/-- A sublinear function on a finite-dimensional real normed space is locally Lipschitz. -/
theorem locallyLipschitz (hg : g.Sublinear) : LocallyLipschitz g :=
  hg.convexOn_univ.locallyLipschitz

/-- Every sublinear function on a finite-dimensional real normed space is continuous.
Specializing to `Fin n → ℝ` recovers continuity on `ℝ^n`. -/
theorem continuous (hg : g.Sublinear) : Continuous g := by
  exact hg.locallyLipschitz.continuous

end Continuous

end Sublinear

end Function

section UnitSublevelSet

open Set

variable {n : ℕ} {g : (Fin n → ℝ) → ℝ}

/-- The unit sublevel set `K = {r : ℝ^n | g r ≤ 1}` attached to `g : ℝ^n → ℝ`. -/
def sublinear_unit_sublevel_set (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {r | g r ≤ 1}

/-- Membership in `sublinear_unit_sublevel_set g` is exactly the defining inequality `g r ≤ 1`. -/
theorem mem_sublinear_unit_sublevel_set {r : Fin n → ℝ} :
    r ∈ sublinear_unit_sublevel_set g ↔ g r ≤ 1 :=
  Iff.rfl

/-- The unit sublevel set `K = {r : ℝ^n | g r ≤ 1}` of a sublinear function
`g : ℝ^n → ℝ` is closed. -/
theorem isClosed_sublinear_unit_sublevel_set (hg_sublinear : g.Sublinear) :
    IsClosed (sublinear_unit_sublevel_set g) := by
  change IsClosed (g ⁻¹' Set.Iic (1 : ℝ))
  exact isClosed_Iic.preimage hg_sublinear.continuous

/-- The unit sublevel set `K = {r : ℝ^n | g r ≤ 1}` of a sublinear function
`g : ℝ^n → ℝ` is convex. -/
theorem convex_sublinear_unit_sublevel_set (hg_sublinear : g.Sublinear) :
    Convex ℝ (sublinear_unit_sublevel_set g) := by
  simpa [sublinear_unit_sublevel_set] using hg_sublinear.convexOn_univ.convex_le (1 : ℝ)

/-- The origin belongs to the interior of the unit sublevel set
`K = {r : ℝ^n | g r ≤ 1}` of a sublinear function `g : ℝ^n → ℝ`. -/
theorem zero_mem_interior_sublinear_unit_sublevel_set (hg_sublinear : g.Sublinear) :
    (0 : Fin n → ℝ) ∈ interior (sublinear_unit_sublevel_set g) := by
  have hcont0 : ContinuousAt g (0 : Fin n → ℝ) := hg_sublinear.continuous.continuousAt
  have hlt : g ⁻¹' Set.Iio (1 : ℝ) ∈ nhds (0 : Fin n → ℝ) := by
    exact hcont0.preimage_mem_nhds <| isOpen_Iio.mem_nhds <| by
      simp [hg_sublinear.map_zero]
  have hsubset : g ⁻¹' Set.Iio (1 : ℝ) ⊆ sublinear_unit_sublevel_set g := by
    intro r hr
    simpa [sublinear_unit_sublevel_set] using hr.le
  have hnhds : sublinear_unit_sublevel_set g ∈ nhds (0 : Fin n → ℝ) :=
    Filter.mem_of_superset hlt hsubset
  exact mem_interior_iff_mem_nhds.2 hnhds

end UnitSublevelSet

/-- A linear functional dominated by the sum of two positively homogeneous subadditive functions
splits into linear functionals dominated by the respective functions. -/
lemma exists_linearSplit_le_sublinearSum
    {p₁ p₂ : E → ℝ} {g : Module.Dual ℝ E}
    (hp₁_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₁ (a • v) = a * p₁ v)
    (hp₁_add : ∀ u v : E, p₁ (u + v) ≤ p₁ u + p₁ v)
    (hp₂_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₂ (a • v) = a * p₂ v)
    (hp₂_add : ∀ u v : E, p₂ (u + v) ≤ p₂ u + p₂ v)
    (hg : ∀ d : E, g d ≤ p₁ d + p₂ d) :
    ∃ g₁ g₂ : Module.Dual ℝ E,
      g = g₁ + g₂ ∧
        (∀ d : E, g₁ d ≤ p₁ d) ∧
        ∀ d : E, g₂ d ≤ p₂ d := by
  let diag : Submodule ℝ (E × E) := {
    carrier := {z : E × E | z.1 = z.2}
    zero_mem' := by simp
    add_mem' := by
      intro z w hz hw
      change z.1 = z.2 at hz
      change w.1 = w.2 at hw
      simp [hz, hw]
    smul_mem' := by
      intro a z hz
      change z.1 = z.2 at hz
      simp [hz] }
  let φ : (E × E) →ₗ.[ℝ] ℝ := {
    domain := diag
    toFun := {
      toFun := fun z ↦ g (z : E × E).1
      map_add' := by
        intro z w
        simp
      map_smul' := by
        intro a z
        simp } }
  let N : E × E → ℝ := fun z ↦ p₁ z.1 + p₂ z.2
  have hN_hom : ∀ a : ℝ, 0 < a → ∀ z : E × E, N (a • z) = a * N z := by
    intro a ha z
    -- The product majorant is positively homogeneous because each coordinate majorant is.
    calc
      N (a • z) = p₁ (a • z.1) + p₂ (a • z.2) := by rfl
      _ = a * p₁ z.1 + a * p₂ z.2 := by rw [hp₁_hom a ha, hp₂_hom a ha]
      _ = a * N z := by ring
  have hN_add : ∀ z w : E × E, N (z + w) ≤ N z + N w := by
    intro z w
    -- Subadditivity on each coordinate gives subadditivity on the product.
    calc
      N (z + w) = p₁ (z.1 + w.1) + p₂ (z.2 + w.2) := by rfl
      _ ≤ (p₁ z.1 + p₁ w.1) + (p₂ z.2 + p₂ w.2) := by
        exact add_le_add (hp₁_add z.1 w.1) (hp₂_add z.2 w.2)
      _ = N z + N w := by ring
  have hφ_le : ∀ z : φ.domain, φ z ≤ N z := by
    intro z
    -- On the diagonal subspace, the domination hypothesis reads exactly `g d ≤ p₁ d + p₂ d`.
    have hz : (z : E × E).1 = (z : E × E).2 := z.2
    simpa [φ, N, hz] using hg (z : E × E).1
  obtain ⟨G, hG_ext, hG_le⟩ := exists_extension_of_le_sublinear φ N hN_hom hN_add hφ_le
  let g₁ : Module.Dual ℝ E := G.comp (LinearMap.inl ℝ E E)
  let g₂ : Module.Dual ℝ E := G.comp (LinearMap.inr ℝ E E)
  have hp₁_zero : p₁ (0 : E) = 0 := by
    have hzero : p₁ (0 : E) = 2 * p₁ (0 : E) := by
      simpa using hp₁_hom 2 (by norm_num) (0 : E)
    linarith
  have hp₂_zero : p₂ (0 : E) = 0 := by
    have hzero : p₂ (0 : E) = 2 * p₂ (0 : E) := by
      simpa using hp₂_hom 2 (by norm_num) (0 : E)
    linarith
  have hg_diag : ∀ d : E, G (d, d) = g d := by
    intro d
    let z : diag := ⟨(d, d), rfl⟩
    simpa [φ, z] using hG_ext z
  have hg_eq : g = g₁ + g₂ := by
    ext d
    -- The extension equals `g` on the diagonal and splits across the two coordinate axes.
    have hpair : ((d, d) : E × E) = ((d, (0 : E)) : E × E) + (0, d) := by
      ext <;> simp
    calc
      g d = G (d, d) := by symm; exact hg_diag d
      _ = G (((d, (0 : E)) : E × E) + (0, d)) := by rw [hpair]
      _ = G (d, (0 : E)) + G (0, d) := by rw [map_add]
      _ = g₁ d + g₂ d := by rfl
  have hg₁_le : ∀ d : E, g₁ d ≤ p₁ d := by
    intro d
    -- Evaluate the global domination on the first coordinate axis.
    simpa [g₁, N, hp₂_zero] using hG_le (d, (0 : E))
  have hg₂_le : ∀ d : E, g₂ d ≤ p₂ d := by
    intro d
    -- Evaluate the global domination on the second coordinate axis.
    simpa [g₂, N, hp₁_zero] using hG_le ((0 : E), d)
  exact ⟨g₁, g₂, hg_eq, hg₁_le, hg₂_le⟩

end

@[expose] public section

universe v

namespace ERealFunction

section Additive

variable {H : Type v} [Add H]

/-- An extended-real-valued function is subadditive if its value at a sum is bounded above by
the sum of its values at any two points in its effective domain. -/
def Subadditive (f : H → EReal) : Prop :=
  ∀ ⦃x y : H⦄, x ∈ effective_domain f → y ∈ effective_domain f → f (x + y) ≤ f x + f y

/-- A subadditive extended-real-valued function satisfies the sum inequality at any two points
in its effective domain. -/
theorem Subadditive.map_add_le {f : H → EReal} (hf : Subadditive f) {x y : H}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) :
    f (x + y) ≤ f x + f y :=
  hf hx hy

end Additive

section RealScalarAction

variable {H : Type v} [Add H] [SMul ℝ H]

/-- An extended-real-valued function is sublinear if it is positively homogeneous and
subadditive on its effective domain. -/
def Sublinear (f : H → EReal) : Prop :=
  PositivelyHomogeneous f ∧ Subadditive f

/-- A sublinear extended-real-valued function is homogeneous for positive real scalars. -/
theorem Sublinear.positivelyHomogeneous {f : H → EReal} (hf : Sublinear f) :
    PositivelyHomogeneous f :=
  hf.1

/-- A sublinear extended-real-valued function is subadditive on its effective domain. -/
theorem Sublinear.subadditive {f : H → EReal} (hf : Sublinear f) :
    Subadditive f :=
  hf.2

end RealScalarAction

end ERealFunction
