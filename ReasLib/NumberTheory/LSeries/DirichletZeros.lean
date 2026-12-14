import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Zero conditions for the Riemann zeta function and Dirichlet L-functions. -/

/-- The compact proof's name for Mathlib's Riemann hypothesis. -/
def RiemannZetaZerosOnLine : Prop := RiemannHypothesis

/-- Nonvanishing to the right of the critical line, except at the principal pole. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The nontrivial zeros of a single character lie on the critical line. -/
def DirichletCharacter.ZerosOnLine {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The critical strip statement for all moduli and characters. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.ZerosOnLine

/-- The critical strip statement restricted to primitive characters. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ.ZerosOnLine

/-- Restrict the zero statement to primitive characters. -/
theorem DirichletLZerosOnLine.primitive (h : DirichletLZerosOnLine) :
    PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ h N χ
