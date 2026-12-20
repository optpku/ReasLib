/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Restricted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity

import Mathlib.Tactic.FieldSimp

/-!
# A first-order language for restricted analytic functions

The ordered-ring language is expanded by restricted analytic functions, total
inversion, and positive integer-degree roots. In the real interpretation,
each restricted analytic function is extended by zero outside its closed cube.

The real structure satisfies a universal theory expressing this zero convention
and substitution identities certified on the relevant cubes. The substitution
axioms also relate two rescalings of the same analytic germ in models with the
prescribed real constants and multiplication, whenever the arguments satisfy
the cube conditions.
-/

@[expose] public section

open FirstOrder
open FirstOrder.Language
open scoped ENNReal

namespace RestrictedAnalytic

/-- Functions extending ordered rings by restricted series,
total inverse, and the positive nth-root functions. -/
inductive FunctionSymbol : ℕ → Type
  | ring {arity : ℕ} (symbol : Language.ring.Functions arity) : FunctionSymbol arity
  | analytic {arity : ℕ} (symbol : Symbol arity) : FunctionSymbol arity
  | inverse : FunctionSymbol 1
  | root (degree : ℕ) (positive : 0 < degree) : FunctionSymbol 1

/-- The restricted-analytic language with one order relation. -/
abbrev language : Language where
  Functions := FunctionSymbol
  Relations := fun arity ↦ PLift (arity = 2)

/-- Standard real interpretation, extending each restricted
analytic function by zero off its closed cube. -/
noncomputable instance realStructure : language.Structure ℝ where
  funMap {_} symbol := match symbol with
    | .ring symbol => @Structure.funMap _ ℝ (Ring.compatibleRingOfRing ℝ).toStructure _ symbol
    | .analytic symbol => fun point ↦
        @dite ℝ (point ∈ cube _) (inferInstanceAs (Decidable (‖point‖ ≤ 1)))
          (fun inside ↦ symbol.val ⟨point, inside⟩) (fun _ ↦ 0)
    | .inverse => fun point ↦ (point 0)⁻¹
    | .root degree _ => fun point ↦ if 0 < point 0 then point 0 ^ (1 / (degree : ℝ)) else 0
  RelMap symbol point := point (Fin.cast symbol.down.symm 0) ≤ point (Fin.cast symbol.down.symm 1)

/-- On the closed cube the real interpretation of an analytic symbol is its restricted
function value, which agrees with its representing series. -/
lemma funMap_analytic_of_mem {arity : ℕ} (symbol : Symbol arity)
    (point : Fin arity → ℝ) (inside : point ∈ cube arity) :
    Structure.funMap (L := language) (.analytic symbol) point = symbol.val ⟨point, inside⟩ := by
  -- Select the inside branch without exposing the coefficients.
  change (if h : ‖point‖ ≤ 1 then symbol.val ⟨point, h⟩ else 0) = _
  exact dite_eq_left (show ‖point‖ ≤ 1 from inside)

/-- Outside the closed cube the interpretation is zero. -/
lemma funMap_analytic_of_notMem {arity : ℕ} (symbol : Symbol arity)
    (point : Fin arity → ℝ) (outside : point ∉ cube arity) :
    Structure.funMap (L := language) (.analytic symbol) point = 0 := by
  -- Select the zero branch independently of the particular analytic symbol.
  change (if h : ‖point‖ ≤ 1 then symbol.val ⟨point, h⟩ else 0) = _
  exact dite_eq_right (show ¬ ‖point‖ ≤ 1 from outside)

/-- The tuple of in-scope variables in a formula without free variables. -/
def boundVariables (arity : ℕ) : Fin arity → language.Term (Empty ⊕ Fin arity) :=
  fun index ↦ .var (.inr index)

/-- The coordinatewise closed-cube guard on a tuple of terms. -/
noncomputable def cubeGuard {arity contextSize : ℕ} {free : Type*}
    (terms : Fin arity → language.Term (free ⊕ Fin contextSize)) :
    language.BoundedFormula free contextSize :=
  let one : language.Term (free ⊕ Fin contextSize) := .func (.ring Ring.oneFunc) Fin.elim0
  let negOne : language.Term (free ⊕ Fin contextSize) :=
    .func (.ring Ring.negFunc) (fun _ ↦ one)
  BoundedFormula.iInf fun index ↦
    (.rel (l := 2) ⟨rfl⟩ ![negOne, terms index]) ⊓ (.rel (l := 2) ⟨rfl⟩ ![terms index, one])

/-- The cube guard is quantifier-free, including for empty tuples. -/
lemma cubeGuard_isQF {arity contextSize : ℕ}
    (terms : Fin arity → language.Term (Empty ⊕ Fin contextSize)) : (cubeGuard terms).IsQF := by
  -- The guard is a finite conjunction of pairs of atomic order relations.
  unfold cubeGuard BoundedFormula.iInf
  dsimp only
  generalize ((@Finset.univ (Fin arity) (Fintype.ofFinite (Fin arity))).toList) = indices
  induction indices with
  | nil => exact BoundedFormula.IsQF.top
  | cons index indices inductionHypothesis =>
      exact ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF).inf inductionHypothesis

/-- The guard in the real structure recognizes exactly the closed cube. -/
lemma realize_cubeGuard {arity contextSize : ℕ}
    {free : Type*} (terms : Fin arity → language.Term (free ⊕ Fin contextSize))
    (valuation : free → ℝ) (point : Fin contextSize → ℝ) :
    (cubeGuard terms).Realize valuation point ↔
      (fun index ↦ (terms index).realize (Sum.elim valuation point)) ∈ cube arity := by
  -- The two order comparisons at each coordinate are the inequalities defining the cube.
  rw [mem_cube_iff, cubeGuard, BoundedFormula.realize_iInf]
  simp only [BoundedFormula.realize_inf, BoundedFormula.Realize]
  rfl

/-- Universal closure preserves universality. -/
private lemma universalClosure {arity : ℕ} {matrix : language.BoundedFormula Empty arity}
    (universal : matrix.IsUniversal) : matrix.alls.IsUniversal := by
  -- Add one universal binder at a time without changing the underlying matrix.
  induction arity with
  | zero => exact universal
  | succ arity inductionHypothesis => exact inductionHypothesis universal.all

/-- The zero convention for a symbol, as a universal sentence. -/
noncomputable def zeroOffCubeSentence {arity : ℕ} (symbol : Symbol arity) : language.Sentence :=
  ((cubeGuard (boundVariables arity)).not.imp
    ((Term.func (FunctionSymbol.analytic symbol) (boundVariables arity)).bdEqual
      (Term.func (FunctionSymbol.ring Ring.zeroFunc) Fin.elim0))).alls

/-- A guarded change of arguments equates the original analytic
symbol at the new arguments with the transformed symbol at the original arguments. -/
noncomputable def substitutionSentence {arity contextSize : ℕ} (symbol : Symbol arity)
    (substituted : Symbol contextSize)
    (arguments : Fin arity → language.Term (Empty ⊕ Fin contextSize)) : language.Sentence :=
  ((cubeGuard (boundVariables contextSize) ⊓ cubeGuard arguments).imp
    ((Term.func (FunctionSymbol.analytic symbol) arguments).bdEqual
      (Term.func (FunctionSymbol.analytic substituted) (boundVariables contextSize)))).alls

/-- Admissible substitutions are those whose two series evaluations
agree on the guarded domain in the real structure. -/
def ValidSubstitution {arity contextSize : ℕ} (symbol : Symbol arity) (substituted : Symbol contextSize)
    (arguments : Fin arity → language.Term (Empty ⊕ Fin contextSize)) : Prop :=
  ∀ (valuation : Empty → ℝ) (point : cube contextSize) (inside :
      (fun index ↦ (arguments index).realize (Sum.elim valuation point.val)) ∈ cube arity),
    symbol.val ⟨_, inside⟩ = substituted.val point

/-- The fragment of the universal analytic schemes for off-cube
evaluation and guarded substitutions. The latter include polynomial substitution and the
affine changes of variables for recentering whenever their series identities are certified. -/
inductive AnalyticScheme : language.Sentence → Prop
  | zeroOffCube {arity : ℕ} (symbol : Symbol arity) : AnalyticScheme (zeroOffCubeSentence symbol)
  | substitution {arity contextSize : ℕ} (symbol : Symbol arity) (substituted : Symbol contextSize)
      (arguments : Fin arity → language.Term (Empty ⊕ Fin contextSize))
      (valid : ValidSubstitution symbol substituted arguments) :
      AnalyticScheme (substitutionSentence symbol substituted arguments)

/-- The analytic scheme fragment, as a set of first-order sentences. -/
def analyticTheory : language.Theory := {sentence | AnalyticScheme sentence}

/-- Every sentence in the analytic scheme fragment is universal. -/
instance isUniversal_analyticTheory : analyticTheory.IsUniversal := by
  constructor
  intro sentence member
  -- Both sentence forms close a quantifier-free implication.
  cases (member : AnalyticScheme sentence) with
  | zeroOffCube symbol =>
      exact universalClosure (((cubeGuard_isQF _).not.imp
        (BoundedFormula.IsAtomic.equal _ _).isQF).isUniversal)
  | substitution symbol substituted arguments valid =>
      exact universalClosure ((((cubeGuard_isQF _).inf (cubeGuard_isQF _)).imp
        (BoundedFormula.IsAtomic.equal _ _).isQF).isUniversal)

/-- The standard real interpretation satisfies the analytic schemes. -/
instance real_model_analyticTheory : ℝ ⊨ analyticTheory := by
  refine ⟨fun sentence member ↦ ?_⟩
  cases (member : AnalyticScheme sentence) with
  | @zeroOffCube arity symbol =>
      -- Outside the cube, the interpretation chooses its zero branch.
      simp only [zeroOffCubeSentence, Sentence.Realize, BoundedFormula.realize_alls,
        BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_cubeGuard,
        BoundedFormula.realize_bdEqual, Term.realize_func, boundVariables, Term.realize_var,
        Sum.elim_inr]
      intro point outside
      exact funMap_analytic_of_notMem symbol point outside
  | substitution symbol substituted arguments valid =>
      -- Inside both cubes, the two symbol values reduce to the certified series identity.
      simp only [substitutionSentence, Sentence.Realize, BoundedFormula.realize_alls,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_cubeGuard,
        BoundedFormula.realize_bdEqual, Term.realize_func, boundVariables, Term.realize_var,
        Sum.elim_inr]
      intro point inside
      rw [funMap_analytic_of_mem symbol _ inside.2, funMap_analytic_of_mem substituted _ inside.1]
      exact valid _ ⟨point, inside.1⟩ inside.2

/-- In any model of the analytic fragment, a certified change
of arguments can be applied once both guards hold. -/
lemma funMap_substitution {Model : Type*} [language.Structure Model] [Model ⊨ analyticTheory]
    {arity contextSize : ℕ} {symbol : Symbol arity} {substituted : Symbol contextSize}
    {arguments : Fin arity → language.Term (Empty ⊕ Fin contextSize)}
    (valid : ValidSubstitution symbol substituted arguments) (point : Fin contextSize → Model)
    (valuation : Empty → Model)
    (pointInside : (cubeGuard (boundVariables contextSize)).Realize valuation point)
    (argumentsInside : (cubeGuard arguments).Realize valuation point) :
    Structure.funMap (L := language) (.analytic symbol)
        (fun index ↦ (arguments index).realize (Sum.elim valuation point)) =
      Structure.funMap (L := language) (.analytic substituted) point := by
  -- Specialize the universal sentence, then replace its empty valuation by the given one.
  have sentence : Model ⊨ substitutionSentence symbol substituted arguments :=
    analyticTheory.realize_sentence_of_mem (AnalyticScheme.substitution _ _ _ valid)
  have sameValuation : valuation = default := Subsingleton.elim _ _
  subst valuation
  simp only [substitutionSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    Term.realize_func, boundVariables, Term.realize_var, Sum.elim_inr] at sentence
  exact sentence point ⟨pointInside, argumentsInside⟩

/-- Real evaluation of a nullary analytic symbol for a constant. -/
lemma funMap_constantSymbol (value : ℝ) (point : Fin 0 → ℝ) :
    Structure.funMap (L := language) (.analytic (constantSymbol value)) point = value := by
  -- The empty tuple is always in the closed cube.
  have inside : point ∈ cube 0 := mem_cube_iff.mpr (fun index ↦ Fin.elim0 index)
  exact (funMap_analytic_of_mem _ _ inside).trans
    ((exists_constantSymbol value).choose_spec ⟨point, inside⟩)

/-- The tuple of linear terms that multiplies each coordinate by a real constant. -/
noncomputable def dilationTerms (scale : ℝ) (arity : ℕ) :
    Fin arity → language.Term (Empty ⊕ Fin arity) :=
  fun index ↦ Term.func (FunctionSymbol.ring Ring.mulFunc)
    ![Term.func (FunctionSymbol.analytic (constantSymbol scale)) Fin.elim0, boundVariables arity index]

/-- The dilation terms compute scalar multiplication whenever the
ring multiplication and the chosen constant have their prescribed interpretations. -/
lemma realize_dilationTerms {Model : Type*} [language.Structure Model] [Mul Model]
    (scale : ℝ) (scalar : Model)
    (mulMap : ∀ args : Fin 2 → Model,
      Structure.funMap (L := language) (.ring Ring.mulFunc) args = args 0 * args 1)
    (constantMap : ∀ args : Fin 0 → Model,
      Structure.funMap (L := language) (.analytic (constantSymbol scale)) args = scalar)
    {arity : ℕ} (point : Fin arity → Model) (valuation : Empty → Model) (index : Fin arity) :
    (dilationTerms scale arity index).realize (Sum.elim valuation point) = scalar * point index := by
  -- Evaluate the binary multiplication after evaluating its nullary and variable inputs.
  simp only [dilationTerms, Term.realize_func, mulMap, Matrix.cons_val_zero, constantMap,
    Matrix.cons_val_one, boundVariables, Term.realize_var, Sum.elim_inr]

/-- Two restrictions of the same germ rescaled by two factors are related by the
guarded substitution of their ratio when the first factor is nonzero. -/
lemma validSubstitution_of_rescaling {arity : ℕ} {function : (Fin arity → ℝ) → ℝ}
    {first second : Symbol arity} {large small : ℝ} (largeNonzero : large ≠ 0)
    (firstEval : ∀ point : cube arity, first.val point = function (large • point.val))
    (secondEval : ∀ point : cube arity, second.val point = function (small • point.val)) :
    ValidSubstitution first second (dilationTerms (small / large) arity) := by
  intro valuation point inside
  -- The underlying germ sees the same tuple in both evaluations.
  rw [firstEval, secondEval]
  congr 1
  funext index
  have dilate := realize_dilationTerms (small / large) (small / large)
    (fun _ ↦ rfl) (funMap_constantSymbol _) point.val valuation index
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (congrArg (large * ·) dilate).trans
    ((mul_assoc large (small / large) (point.val index)).symm.trans
      (congrArg (· * point.val index) (mul_div_cancel₀ small largeNonzero)))

/-- In an analytic model with the prescribed real constants
and multiplication, rescaling the same germ in two ways does not change its value.
The cube guards express the domain conditions on the two inverse-scaled tuples. -/
lemma funMap_rescaled_eq {Model : Type*} [Field Model] [language.Structure Model]
    [Model ⊨ analyticTheory] (embedding : ℝ →+* Model)
    (mulMap : ∀ args : Fin 2 → Model,
      Structure.funMap (L := language) (.ring Ring.mulFunc) args = args 0 * args 1)
    (constantMap : ∀ value : ℝ, ∀ args : Fin 0 → Model,
      Structure.funMap (L := language) (.analytic (constantSymbol value)) args = embedding value)
    {arity : ℕ} {function : (Fin arity → ℝ) → ℝ} {first second : Symbol arity}
    {large small : ℝ} (largeNonzero : large ≠ 0) (smallNonzero : small ≠ 0)
    (firstEval : ∀ point : cube arity, first.val point = function (large • point.val))
    (secondEval : ∀ point : cube arity, second.val point = function (small • point.val))
    (point : Fin arity → Model) (valuation : Empty → Model)
    (smallInside : (cubeGuard (boundVariables arity)).Realize valuation
      (fun index ↦ point index / embedding small))
    (dilatedInside : (cubeGuard (dilationTerms (small / large) arity)).Realize valuation
      (fun index ↦ point index / embedding small)) :
    Structure.funMap (L := language) (.analytic first) (fun index ↦ point index / embedding large) =
      Structure.funMap (L := language) (.analytic second) (fun index ↦ point index / embedding small) := by
  -- First compare the syntactic substitution with the tuple divided by the larger scale.
  have inputs : (fun index ↦ (dilationTerms (small / large) arity index).realize
      (Sum.elim valuation (fun i ↦ point i / embedding small))) =
      fun index ↦ point index / embedding large := by
    funext index
    rw [realize_dilationTerms _ _ mulMap (constantMap _), map_div₀]
    have mappedSmall : embedding small ≠ 0 := (map_ne_zero embedding).2 smallNonzero
    have mappedLarge : embedding large ≠ 0 := (map_ne_zero embedding).2 largeNonzero
    field_simp [mappedSmall, mappedLarge]
  -- Apply the model's substitution identity at the tuple divided by the smaller scale.
  rw [← inputs]
  exact funMap_substitution (validSubstitution_of_rescaling largeNonzero firstEval secondEval)
    _ _ smallInside dilatedInside

end RestrictedAnalytic
