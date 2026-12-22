/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.Algebra.Module.CompositionSeries.Factor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Endomorphisms of finite-length modules

This file owns the determinant, trace, and characteristic polynomial of an endomorphism of a
finite-length module over a local ring.  The concrete values are computed on the simple factors of
an endomorphism-stable composition series; the Jordan--Hölder uniqueness theorems make the values
independent of the chosen stable series.
-/

@[expose] public section

noncomputable section

open CategoryTheory IsLocalRing ModuleCat Polynomial
open Module.CompositionSeries
open scoped BigOperators TensorProduct

universe u v

namespace Module.End

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The polynomial-module structure in which `X` acts through an endomorphism `φ`. -/
@[stacks 0GSY "polynomial-module structure of an endomorphism"]
abbrev toPolynomialModule (φ : Module.End R M) : Module R[X] M :=
  Module.compHom M (aeval φ).toRingHom

/-- A composition series by `φ`-stable submodules, represented as `R[X]`-submodules. -/
@[stacks 0GSY "endomorphism-stable composition series"]
abbrev StableCompositionSeries (φ : Module.End R M) :=
  let _ : Module R[X] M := φ.toPolynomialModule
  {s : CompositionSeries (Submodule R[X] M) // s.head = ⊥ ∧ s.last = ⊤}

namespace StableCompositionSeries

variable {φ : Module.End R M}

/-- Restricting the polynomial action along `R → R[X]` gives the scalar tower used by the factor
endomorphism. -/
@[stacks 0GSY "scalar tower on a stable composition factor"]
noncomputable instance factorIsScalarTower
    (s : StableCompositionSeries φ) (i : Fin s.1.length) :
    let _ : Module R[X] M := φ.toPolynomialModule
    let _ : Module R (factor s.1 i) :=
      Module.compHom (factor s.1 i) (C : R →+* R[X])
    IsScalarTower R R[X] (factor s.1 i) := by
  let : Module R[X] M := φ.toPolynomialModule
  let : Module R (factor s.1 i) :=
    Module.compHom (factor s.1 i) (C : R →+* R[X])
  refine ⟨?_⟩
  intro r p x
  rw [Algebra.smul_def]
  exact mul_smul (C r) p x
-- Proof strategy: unfold both `Module.compHom` actions and apply the scalar-tower constructor;
-- evaluation of `C r` on the factor agrees definitionally with the restricted `R`-action.

/-- The `R`-linear endomorphism induced by the action of `X` on a composition factor. -/
@[stacks 0GSY "endomorphism induced on a stable composition factor"]
noncomputable def factorMap (s : StableCompositionSeries φ) (i : Fin s.1.length) :
    let _ : Module R[X] M := φ.toPolynomialModule
    let _ : Module R (factor s.1 i) :=
      Module.compHom (factor s.1 i) (C : R →+* R[X])
    factor s.1 i →ₗ[R] factor s.1 i :=
  -- Local instance justification (defeq pin): the factor inherits the chosen polynomial action.
  letI : Module R[X] M := φ.toPolynomialModule
  -- Local instance justification (defeq pin): restrict that action along the coefficient map.
  letI : Module R (factor s.1 i) :=
    Module.compHom (factor s.1 i) (C : R →+* R[X])
  ((LinearMap.lsmul R[X] (factor s.1 i)) X).restrictScalars R

section LocalRing

variable [IsLocalRing R]

-- Proof strategy: use simplicity of `CompositionSeries.factor` to identify the underlying
-- nonzero `R`-module factor with a residue-field vector space of finite dimension, then transport
-- finite-dimensionality through the canonical tensor/base-change equivalence.

/-- The residue-field endomorphism induced on a simple composition factor. -/
@[stacks 0GSY "residue-field endomorphism on a stable factor"]
noncomputable abbrev factorResidueFieldMap
    (s : StableCompositionSeries φ) (i : Fin s.1.length) :
    let _ : Module R[X] M := φ.toPolynomialModule
    let _ : Module R (factor s.1 i) :=
      Module.compHom (factor s.1 i) (C : R →+* R[X])
    IsLocalRing.ResidueField R ⊗[R] factor s.1 i →ₗ[IsLocalRing.ResidueField R]
      IsLocalRing.ResidueField R ⊗[R] factor s.1 i :=
  -- Local instance justification (defeq pin): the factor inherits the chosen polynomial action.
  letI : Module R[X] M := φ.toPolynomialModule
  -- Local instance justification (defeq pin): use the coefficient-restricted factor module.
  letI : Module R (factor s.1 i) :=
    Module.compHom (factor s.1 i) (C : R →+* R[X])
  (factorMap s i).baseChange (IsLocalRing.ResidueField R)

/-- The determinant contributed by one simple composition factor. -/
@[stacks 0GSY "determinant of a stable composition factor"]
noncomputable def factorDet (s : StableCompositionSeries φ) (i : Fin s.1.length) :
    IsLocalRing.ResidueField R :=
  -- Local instance justification (defeq pin): the factor inherits the chosen polynomial action.
  letI : Module R[X] M := φ.toPolynomialModule
  -- Local instance justification (defeq pin): use the coefficient-restricted factor module.
  letI : Module R (factor s.1 i) :=
    Module.compHom (factor s.1 i) (C : R →+* R[X])
  (factorResidueFieldMap s i).det

/-- The trace contributed by one simple composition factor. -/
@[stacks 0GSY "trace of a stable composition factor"]
noncomputable def factorTrace (s : StableCompositionSeries φ) (i : Fin s.1.length) :
    IsLocalRing.ResidueField R :=
  -- Local instance justification (defeq pin): the factor inherits the chosen polynomial action.
  letI : Module R[X] M := φ.toPolynomialModule
  -- Local instance justification (defeq pin): use the coefficient-restricted factor module.
  letI : Module R (factor s.1 i) :=
    Module.compHom (factor s.1 i) (C : R →+* R[X])
  LinearMap.trace (IsLocalRing.ResidueField R)
    (IsLocalRing.ResidueField R ⊗[R] factor s.1 i) (factorResidueFieldMap s i)

/-- The determinant computed from a chosen stable composition series. -/
@[stacks 0GSY "determinant computed from a stable composition series"]
noncomputable def det (s : StableCompositionSeries φ) : IsLocalRing.ResidueField R :=
  ∏ i : Fin s.1.length, factorDet s i

/-- The trace computed from a chosen stable composition series. -/
@[stacks 0GSY "trace computed from a stable composition series"]
noncomputable def trace (s : StableCompositionSeries φ) : IsLocalRing.ResidueField R :=
  ∑ i : Fin s.1.length, factorTrace s i

end LocalRing

end StableCompositionSeries

section LocalRing

variable [IsLocalRing R]

omit [IsLocalRing R] in
private theorem nonempty_stableCompositionSeries [IsNoetherian R M] [IsArtinian R M]
    (φ : Module.End R M) : Nonempty (StableCompositionSeries φ) := by
  let : Module R[X] M := φ.toPolynomialModule
  let : IsScalarTower R R[X] M :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      change (aeval φ) (C r) x = r • x
      simp
  let : IsNoetherian R[X] M := isNoetherian_of_tower R inferInstance
  let : IsArtinian R[X] M := isArtinian_of_tower R inferInstance
  obtain ⟨s, hs⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R[X] M
  exact ⟨⟨s, hs⟩⟩

-- Proof strategy: obtain stable composition series from finite length over `R[X]`; compare any two
-- by Jordan--Hölder, transport the conjugate residue-field factor maps along the factor
-- equivalences, and use determinant invariance plus permutation invariance of the finite product.

-- Proof strategy: use the same Jordan--Hölder matching of stable factors as for determinant;
-- trace is invariant under conjugacy and the matched factor traces have the same finite sum.

-- Proof strategy: match the stable composition factors by Jordan--Hölder, use characteristic-
-- polynomial invariance under the induced conjugacies, and compare the products after reindexing.

/-- A fixed endomorphism-stable composition series of a finite-length module. -/
private noncomputable def someStableCompositionSeries
    (φ : Module.End R M) (hM : IsFiniteLength R M) : StableCompositionSeries φ :=
  -- Local instance justification (defeq pin): use the polynomial action determined by `φ`.
  letI : Module R[X] M := φ.toPolynomialModule
  -- Local instance justification (proof-local temporary data): the polynomial action restricts to the original `R`-module structure.
  letI : IsScalarTower R R[X] M :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      change (aeval φ) (C r) x = r • x
      simp
  -- Local instance justification (proof-local temporary data): stable submodules inherit the ascending-chain condition from the finite-length `R`-module.
  letI : IsNoetherian R[X] M :=
    isNoetherian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  -- Local instance justification (proof-local temporary data): stable submodules inherit the descending-chain condition from the finite-length `R`-module.
  letI : IsArtinian R[X] M :=
    isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).2
  let h := exists_compositionSeries_of_isNoetherian_isArtinian R[X] M
  ⟨h.choose, h.choose_spec⟩

/-- The determinant of an endomorphism of a finite-length module over a local ring. -/
@[no_expose, stacks 0GSY "determinant of a finite-length endomorphism"]
noncomputable def finiteLengthDeterminant
    (φ : Module.End R M) (hM : IsFiniteLength R M) : IsLocalRing.ResidueField R :=
  (someStableCompositionSeries φ hM).det

/-- The trace of an endomorphism of a finite-length module over a local ring. -/
@[no_expose, stacks 0GSY "trace of a finite-length endomorphism"]
noncomputable def finiteLengthTrace
    (φ : Module.End R M) (hM : IsFiniteLength R M) : IsLocalRing.ResidueField R :=
  (someStableCompositionSeries φ hM).trace

-- Proof strategy: use `existsUnique_stableDet` to compare the fixed stable series with `s`.

-- Proof strategy: use `existsUnique_stableTrace` to compare the fixed stable series with `s`.

-- Proof strategy: use `existsUnique_stableCharpoly` to compare the fixed stable series with `s`.

end LocalRing

end Module.End

section ShortExact

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}
variable (φ₁ : Module.End R S.X₁) (φ₂ : Module.End R S.X₂) (φ₃ : Module.End R S.X₃)
variable (hX₁ : IsFiniteLength R S.X₁) (hX₂ : IsFiniteLength R S.X₂)
variable (hX₃ : IsFiniteLength R S.X₃)

namespace Module.End

-- Proof strategy: choose stable composition series for the outer endomorphisms, splice them
-- through the compatible short exact row to a stable series for `φ₂`, and reduce all three values
-- with `finiteLengthDeterminant_eq_det`; the spliced factor product splits into the two outer
-- products.

-- Proof strategy: use the same compatible spliced stable series as for determinant, reduce with
-- `finiteLengthTrace_eq_trace`, and split the finite sum of factor traces at the splice point.

-- Proof strategy: splice compatible stable composition series across the short exact row, rewrite
-- with `finiteLengthCharpoly_eq_charpoly`, and split the product of factor characteristic
-- polynomials into the two outer products.

end Module.End

end ShortExact

end
