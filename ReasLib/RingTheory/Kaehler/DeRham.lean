/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.DeRham
public import ReasLib.LinearAlgebra.Quotient.Descent
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The algebraic de Rham complex

@stack 0FKF
@stack 0FKG

This file owns an explicit presentation of algebraic differential forms.  The degree `p` form
module is the free `B`-module on symbols `b₀ db₁ ∧ ... ∧ dbₚ`, modulo exactly the relations seen in
the standard exterior power.  Restriction of scalars produces the `A`-module underlying the de Rham
complex, whose differential is induced directly on generators.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u

namespace KaehlerDifferential.DeRham

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- An index for a basic `p`-form `b₀ db₁ ∧ ... ∧ dbₚ`. -/
abbrev Generator (B : Type u) (p : ℕ) := B × (Fin p → B)

/-- The free `B`-module on basic `p`-forms. -/
abbrev Free (B : Type u) [CommRing B] (p : ℕ) := Generator B p →₀ B

/-- The free `B`-module on basic `p`-forms, bundled as a module object. -/
abbrev free (p : ℕ) : ModuleCat.{u} B := ModuleCat.of B (Free B p)

/-- The standard exterior-power module of relative differential `p`-forms. -/
@[stacks 0FKF]
def exteriorForm (p : ℕ) : ModuleCat.{u} B :=
  ModuleCat.of B (exteriorPower.form B Ω[B⁄A] p)

/-- Evaluation of formal basic forms in the standard exterior-power module. -/
@[stacks 0FKF]
def evaluation (p : ℕ) : free B p ⟶ exteriorForm A B p :=
  ModuleCat.ofHom <| Finsupp.linearCombination B fun x ↦
    DifferentialOperator.DeRham.basicForm (KaehlerDifferential.D A B) p x.1 x.2

/-- Relations between formal basic forms are the kernel of evaluation in the standard exterior
power. -/
abbrev relations (p : ℕ) : Submodule B (free B p) :=
  LinearMap.ker (evaluation A B p).hom

/-- The explicit basic-form presentation of relative differential `p`-forms. -/
@[stacks 0FKF]
abbrev Form (p : ℕ) := Free B p ⧸ relations A B p

/-- Relative differential `p`-forms, retaining their natural `B`-module structure. -/
@[stacks 0FKF]
abbrev form (p : ℕ) : ModuleCat.{u} B := ModuleCat.of B (Form A B p)

/-- The `A`-module underlying relative differential `p`-forms. -/
@[stacks 0FKF]
abbrev term (p : ℕ) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (algebraMap A B)).obj (form A B p)

/-- The quotient map from formal basic forms to relative differential forms. -/
def quotient (p : ℕ) : free B p ⟶ form A B p :=
  ModuleCat.ofHom (relations A B p).mkQ

/-- The class of the basic form `b₀ db₁ ∧ ... ∧ dbₚ`. -/
def basic (p : ℕ) (b₀ : B) (b : Fin p → B) : form A B p :=
  quotient A B p (Finsupp.single (b₀, b) 1)

/-- The class of the exact form `db₁ ∧ ... ∧ dbₚ`. -/
def exact (p : ℕ) (b : Fin p → B) : form A B p :=
  basic A B p 1 b

/-- The evaluation relations viewed after restricting scalars from `B` to `A`. -/
abbrev aRelations (p : ℕ) : Submodule A (free B p) :=
  (relations A B p).restrictScalars A

/-- The scalar-restricted quotient presentation used to define the differential explicitly. -/
abbrev AForm (p : ℕ) := Free B p ⧸ aRelations A B p

/-- The scalar-restricted quotient presentation as an `A`-module object. -/
abbrev aForm (p : ℕ) : ModuleCat.{u} A := ModuleCat.of A (AForm A B p)

/-- The free basic-form module viewed over `A` through the given algebra structure. -/
abbrev aFree (p : ℕ) : ModuleCat.{u} A := ModuleCat.of A (Free B p)

/-- A basic form in the explicit scalar-restricted quotient presentation. -/
def aBasic (p : ℕ) (b₀ : B) (b : Fin p → B) : aForm A B p :=
  (aRelations A B p).mkQ (Finsupp.single (b₀, b) 1)

/-- An exact form in the explicit scalar-restricted quotient presentation. -/
def aExact (p : ℕ) (b : Fin p → B) : aForm A B p :=
  aBasic A B p 1 b

/-- The presented form maps canonically to the standard exterior-power form by evaluation. -/
@[stacks 0FKF]
def toExterior (p : ℕ) : form A B p ⟶ exteriorForm A B p :=
  ModuleCat.ofHom <|
    (relations A B p).liftQ (evaluation A B p).hom le_rfl

/-- Evaluation carries a presented basic form to the corresponding standard exterior form. -/
theorem toExterior_basic (p : ℕ) (b₀ : B) (b : Fin p → B) :
    toExterior A B p (basic A B p b₀ b) =
      DifferentialOperator.DeRham.basicForm (KaehlerDifferential.D A B) p b₀ b := by
  change Finsupp.linearCombination B
    (fun x : Generator B p ↦
      DifferentialOperator.DeRham.basicForm (KaehlerDifferential.D A B) p x.1 x.2)
    (Finsupp.single (b₀, b) 1) = _
  simp

/-- Quotienting by evaluation's kernel already makes the forward comparison injective. -/
theorem toExterior_injective (p : ℕ) :
    Function.Injective (toExterior A B p) := by
  exact LinearMap.ker_eq_bot.mp
    ((relations A B p).ker_liftQ_eq_bot (evaluation A B p).hom le_rfl le_rfl)

namespace ExteriorComparison

/-- Extend a rule on tuples of differential symbols by finite sums in each slot.
This recursion uses the actual coefficients of each finitely supported input. -/
def expand {N : Type u} [AddCommGroup N] [Module B N] :
    (p : ℕ) → ((Fin p → B) → N) → (Fin p → (B →₀ B)) → N
  | 0, f, _ => f Fin.elim0
  | p + 1, f, m => (m 0).sum fun b c ↦
      c • expand p (fun bs ↦ f (Fin.cons b bs)) (Fin.tail m)

/-- On unit differential symbols the finite-sum extension is the original rule. -/
theorem expand_single_one {N : Type u} [AddCommGroup N] [Module B N]
    (p : ℕ) (f : (Fin p → B) → N) (b : Fin p → B) :
    expand B p f (fun i ↦ Finsupp.single (b i) 1) = f b := by
  induction p with
  | zero =>
      exact congrArg f (Subsingleton.elim _ _)
  | succ p ih =>
      simp only [expand, Finsupp.sum_single_index, zero_smul, one_smul]
      change expand B p (fun bs ↦ f (Fin.cons (b 0) bs))
        (fun i ↦ Finsupp.single (b i.succ) 1) = f b
      rw [ih]
      exact congrArg f (Fin.cons_self_tail b)

/-- The explicit multilinear expansion of an exact form on free differential symbols. -/
def freeWedge (p : ℕ) (m : Fin p → (B →₀ B)) : Form A B p :=
  expand B p (exact A B p) m

/-- The canonical map to the symbol presentation is the lift of its universal derivation. -/
def differentialPresentation : Ω[B⁄A] →ₗ[B]
    ((B →₀ B) ⧸ KaehlerDifferential.kerTotal A B) :=
  (KaehlerDifferential.derivationQuotKerTotal A B).liftKaehlerDifferential

end ExteriorComparison

/-- A coefficient in a basic generator is its natural module scalar. -/
theorem basic_eq_smul_exact (p : ℕ) (b₀ : B) (b : Fin p → B) :
    basic A B p b₀ b = b₀ • exact A B p b := by
  apply toExterior_injective A B p
  let f : Form A B p →ₗ[B] exteriorPower.form B Ω[B⁄A] p := (toExterior A B p).hom
  change f (basic A B p b₀ b) = f (b₀ • exact A B p b)
  rw [f.map_smul]
  change toExterior A B p (basic A B p b₀ b) =
    b₀ • toExterior A B p (basic A B p 1 b)
  rw [toExterior_basic, toExterior_basic]
  simp only [DifferentialOperator.DeRham.basicForm, one_smul]
  rfl

/-- Mathlib's canonical degree-zero and degree-one identifications relate the uniform exterior
power to the degreewise exterior-form convention; higher degrees use the identity. -/
def standardExteriorEquiv : (p : ℕ) →
    (⋀[B]^p Ω[B⁄A]) ≃ₗ[B] exteriorForm A B p
  | 0 => exteriorPower.zeroEquiv B Ω[B⁄A]
  | 1 => exteriorPower.oneEquiv B Ω[B⁄A]
  | p + 2 => LinearEquiv.refl B _

section

variable {B B' : Type u} [CommRing B] [CommRing B']

/-- The image of an index for a basic form under a ring homomorphism. -/
def generatorMap (b : B →+* B') (p : ℕ) : Generator B p → Generator B' p :=
  fun x ↦ (b x.1, fun i ↦ b (x.2 i))

/-- The semilinear map on free basic-form modules induced by a map of total rings. -/
def freeMap (b : B →+* B') (p : ℕ) : Free B p →ₛₗ[b] Free B' p :=
  (Finsupp.lmapDomain B' B' (generatorMap b p)).comp
    (Finsupp.mapRange.linearMap b.toSemilinearMap)

/-- The free basic-form map applies the total-ring map to coefficients and entries. -/
theorem freeMap_single (b : B →+* B') (p : ℕ) (x : Generator B p) (c : B) :
    freeMap b p (Finsupp.single x c) =
      Finsupp.single (generatorMap b p x) (b c) := by
  simp [freeMap]

end

namespace SquareNaturality

variable {A A' B B' : Type u}
variable [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
variable [Algebra A B] [Algebra A' B']

/-- Apply the total-ring map to a free differential symbol and its coefficient. -/
def differentialSymbols (b : B →+* B') : (B →₀ B) →ₛₗ[b] (B' →₀ B') :=
  (Finsupp.lmapDomain B' B' b).comp (Finsupp.mapRange.linearMap b.toSemilinearMap)

end SquareNaturality

end KaehlerDifferential.DeRham
