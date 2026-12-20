/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Algebra/Basic.lean
  StacksCore/Algebra/Module/LocalizedModule/Colimit.lean
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Colimit.Module

/-!
# Invertible scalar actions on modules and direct limits

Additional lemmas about the canonical algebra map `R → Module.End R N` sending a scalar to
the endomorphism it induces.
-/

@[expose] public section

universe u v

/-- If `b` acts invertibly on a module and `a ∣ b`, then `a` acts invertibly as well. -/
theorem Module.isUnit_algebraMap_end_of_dvd {R : Type u} [CommSemiring R] {N : Type v}
    [AddCommMonoid N] [Module R N] {a b : R} (h : a ∣ b)
    (hb : IsUnit (algebraMap R (Module.End R N) b)) :
    IsUnit (algebraMap R (Module.End R N) a) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul] at hb
  exact (((Commute.all a c).map (algebraMap R (Module.End R N))).isUnit_mul_iff.mp hb).1

namespace Module.DirectLimit

variable {R ι : Type*} [CommSemiring R] [Preorder ι] {G : ι → Type*}
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] [DecidableEq ι]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [Nonempty ι] [IsDirectedOrder ι]
  [DirectedSystem G (f · · ·)]

/-- If `r : R` acts invertibly on a cofinal set of components of a directed system of
`R`-modules, then it acts invertibly on the direct limit. -/
theorem isUnit_algebraMap_end {r : R}
    (H : ∀ i, ∃ j, i ≤ j ∧ IsUnit (algebraMap R (Module.End R (G j)) r)) :
    IsUnit (algebraMap R (Module.End R (DirectLimit G f)) r) := by
  rw [Module.End.isUnit_iff]
  constructor
  · intro z₁ z₂ hz
    obtain ⟨i, x, y, rfl, rfl⟩ := exists_of₂ z₁ z₂
    simp only [Module.algebraMap_end_apply, ← map_smul] at hz
    obtain ⟨j, hij, hj⟩ := exists_eq_of_of_eq hz
    obtain ⟨k, hjk, hk⟩ := H j
    have hxy : f j k hjk (f i j hij x) = f j k hjk (f i j hij y) :=
      ((Module.End.isUnit_iff _).mp hk).injective <| by
        simpa using DFunLike.congr_arg (f j k hjk) hj
    calc of R ι G f i x = of R ι G f k (f j k hjk (f i j hij x)) := by rw [of_f, of_f]
      _ = of R ι G f k (f j k hjk (f i j hij y)) := by rw [hxy]
      _ = of R ι G f i y := by rw [of_f, of_f]
  · intro z
    obtain ⟨i, x, rfl⟩ := exists_of z
    obtain ⟨j, hij, hj⟩ := H i
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).mp hj).surjective (f i j hij x)
    rw [Module.algebraMap_end_apply] at hy
    exact ⟨of R ι G f j y, by rw [Module.algebraMap_end_apply, ← map_smul, hy, of_f]⟩

end Module.DirectLimit
