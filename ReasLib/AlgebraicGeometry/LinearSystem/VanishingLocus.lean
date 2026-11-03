/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Coordinate
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingLocus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections

/-!
# Tautological vanishing loci of linear systems

A family of global sections of an invertible module on a scheme `X` over a field
determines a tautological section of `p^*𝒪(1) ⊗ q^*L` on `ℙ^n ×_k X`, and hence a
canonical closed subscheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSystem

variable {k : Type u} [Field k]

/-- The fibre product `ℙ^n ×_k X`. -/
abbrev product (X : SchemeOverField k) (n : ℕ) : Scheme :=
  pullback (ProjectiveSpace.toSpec k n) X.hom

/-- The projection `ℙ^n ×_k X ⟶ ℙ^n`. -/
abbrev fst (X : SchemeOverField k) (n : ℕ) :
    product X n ⟶ ProjectiveSpace.scheme k n :=
  pullback.fst (ProjectiveSpace.toSpec k n) X.hom

/-- The projection `ℙ^n ×_k X ⟶ X`. -/
abbrev snd (X : SchemeOverField k) (n : ℕ) :
    product X n ⟶ X.left :=
  pullback.snd (ProjectiveSpace.toSpec k n) X.hom

/-- The global section `∑ i, v i • s i` of `L`. -/
noncomputable def linearCombination
    (X : SchemeOverField k) (L : X.left.Modules) (n : ℕ)
    (s : Fin (n + 1) → SchemeOverField.globalSectionsMod X L)
    (v : Fin (n + 1) → k) : L.sections :=
  RingedSpace.sectionFromTop L (∑ i, v i • s i)

/-- The linear combination is the indicated finite sum of scalar multiples. -/
theorem linearCombination_eq_sum
    (X : SchemeOverField k) (L : X.left.Modules) (n : ℕ)
    (s : Fin (n + 1) → SchemeOverField.globalSectionsMod X L)
    (v : Fin (n + 1) → k) :
    linearCombination X L n s v = RingedSpace.sectionFromTop L (∑ i, v i • s i) :=
  rfl

end AlgebraicGeometry.LinearSystem
