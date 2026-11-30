module

public import Mathlib.ModelTheory.Complexity

public section

open FirstOrder

universe u v w

namespace FirstOrder.Language.Theory

/-- If no finite family of tests covers the realizations of a
formula in a model, compactness gives a valuation avoiding every test in another model. -/
private lemma exists_model_realizing_avoiding {L : Language.{u, v}} {α : Type w}
    {T : L.Theory} {M : Type*} [L.Structure M] [Nonempty M] [M ⊨ T]
    {ι : Type*} [Nonempty ι] (condition : L.Formula α) (test : ι → L.Formula α)
    (avoid : ∀ indexes : Finset ι,
      ∃ values : α → M, condition.Realize values ∧ ∀ i ∈ indexes, ¬(test i).Realize values) :
    ∃ N : T.ModelType.{u, v, max u v w}, ∃ values : α → N,
      condition.Realize values ∧ ∀ i, ¬(test i).Realize values := by
  classical
  -- A counterexample valuation is named by constants; each avoided test is a sentence.
  let embed := L.lhomWithConstants α
  let required : L[[α]].Sentence := Formula.equivSentence condition
  let forbidden (i : ι) : L[[α]].Sentence := Formula.equivSentence (test i).not
  let extended := insert required (embed.onTheory T ∪ Set.range forbidden)
  have finite : extended.IsFinitelySatisfiable := by
    intro fragment sub
    let indexFor (sentence : L[[α]].Sentence) : ι :=
      if named : sentence ∈ Set.range forbidden then named.choose else Classical.choice ‹Nonempty ι›
    obtain ⟨values, conditionTrue, testsFalse⟩ := avoid (fragment.image indexFor)
    -- Local instance justification: the test valuation determines the interpretation
    -- of the new constants; it cannot be inferred from the original structure on M.
    let : (constantsOn α).Structure M := constantsOn.structure values
    have namedValues : (fun a : α ↦ (L.con a : M)) = values := rfl
    have extendedTrue : M ⊨ embed.onTheory T := (embed.onTheory_model T).2 inferInstance
    have fragmentTrue : M ⊨ (fragment : L[[α]].Theory) := by
      refine (Theory.model_iff _).mpr fun sentence member ↦ ?_
      rcases Set.mem_insert_iff.mp (sub member) with same | other
      · subst sentence
        refine (Formula.realize_equivSentence M condition).mpr ?_
        rwa [namedValues]
      rcases other with base | banned
      · exact ((Theory.model_iff _).mp extendedTrue) sentence base
      · have chosen : forbidden (indexFor sentence) = sentence := by
          simpa only [indexFor, dite_eq_left banned] using banned.choose_spec
        have notTrue := testsFalse (indexFor sentence) (Finset.mem_image_of_mem _ member)
        rw [← chosen]
        refine (Formula.realize_equivSentence M _).mpr ?_
        rw [namedValues, Formula.realize_not]
        exact notTrue
    exact @Theory.Model.isSatisfiable _ _ M _ _ fragmentTrue
  -- Read the named counterexample in the reduct of the compactness model.
  obtain ⟨expanded⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr finite
  have baseModel : expanded ⊨ embed.onTheory T :=
    Theory.Model.mono expanded.is_model (fun _ member ↦ Set.mem_insert_of_mem _ (Or.inl member))
  let N : T.ModelType.{u, v, max u v w} :=
    ModelType.reduct embed (@ModelType.of _ (embed.onTheory T) expanded _ baseModel _)
  -- Local instance justification: the notation for realization in the original
  -- language requires the reduct chosen by `embed`, not another structure on expanded.
  let : L.Structure expanded := embed.reduct expanded
  let values (a : α) : N := (L.con a : expanded)
  refine ⟨N, values, ?_, ?_⟩
  · exact (Formula.realize_equivSentence expanded condition).mp
      (Theory.realize_sentence_of_mem extended (Set.mem_insert required _))
  · intro i
    exact (Formula.realize_equivSentence expanded (test i).not).mp
      (Theory.realize_sentence_of_mem extended (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)))

/-- Substituting a term for the single output variable leaves the input valuation
unchanged and assigns the realized term to the output. -/
private lemma realize_subst_output {L : Language} {α A : Type*} [L.Structure A]
    (graph : L.Formula (α ⊕ Unit)) (values : α → A) (term : L.Term α) :
    Formula.Realize (graph.subst (Sum.elim Term.var (fun _ ↦ term))) values ↔
      graph.Realize (Sum.elim values (fun _ ↦ term.realize values)) := by
  -- Evaluate the substitution separately on input and output variables.
  rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize]
  refine Iff.of_eq (congrArg graph.Realize (funext fun x ↦ ?_))
  cases x <;> rfl

/-- In a universal theory whose model embeddings are elementary, a single finite set
of terms supplies a witness in every nonempty fiber of a formula with one output variable. -/
lemma exists_finset_term_cover {L : Language.{u, v}} {α : Type w} [Nonempty α]
    {T : L.Theory} [T.IsUniversal] {M : Type*} [L.Structure M] [Nonempty M] [M ⊨ T]
    (elementary : ∀ (A B : T.ModelType.{u, v, max u v w}) (f : A ↪[L] B),
      ∃ e : A ↪ₑ[L] B, ∀ a, e a = f a)
    (graph : L.Formula (α ⊕ Unit)) : ∃ terms : Finset (L.Term α), ∀ values : α → M,
      (∃ output : M, graph.Realize (Sum.elim values (fun _ ↦ output))) →
      ∃ term ∈ terms, graph.Realize (Sum.elim values (fun _ ↦ term.realize values)) := by
  classical
  -- Substitute term values for the output and keep the existential fiber condition.
  let test (term : L.Term α) : L.Formula α := graph.subst (Sum.elim Term.var (fun _ ↦ term))
  by_contra uncovered
  push Not at uncovered
  have inhabitTerms : Nonempty (L.Term α) := ‹Nonempty α›.map Term.var
  have avoid (terms : Finset (L.Term α)) : ∃ values : α → M,
      (graph.iExs Unit).Realize values ∧ ∀ term ∈ terms, ¬(test term).Realize values := by
    obtain ⟨values, ⟨output, present⟩, missing⟩ := uncovered terms
    exact ⟨values, Formula.realize_iExs.mpr ⟨fun _ ↦ output, present⟩,
      fun term hterm ↦ (realize_subst_output graph values term).not.mpr (missing term hterm)⟩
  obtain ⟨N, values, hasOutput, allAvoided⟩ :=
    exists_model_realizing_avoiding (T := T) (graph.iExs Unit) test avoid
  -- The generated substructure is a nonempty model by universality.
  let generated := Substructure.closure L (Set.range values)
  let generators (a : α) : generated := ⟨values a, Substructure.subset_closure ⟨a, rfl⟩⟩
  have nonemptyGenerated : Nonempty generated := ‹Nonempty α›.map generators
  let A : T.ModelType.{u, v, max u v w} :=
    @ModelType.of L T generated _ inferInstance nonemptyGenerated
  obtain ⟨e, he⟩ := elementary A N generated.subtype
  have ev : e ∘ generators = values := funext fun a ↦ he (generators a)
  -- Elementarity gives an output in the generated substructure; then express it by a term.
  have localOutput : (graph.iExs Unit).Realize generators :=
    (e.map_formula _ generators).mp (ev ▸ hasOutput)
  obtain ⟨outputs, present⟩ := Formula.realize_iExs.mp localOutput
  let output := outputs ()
  have outputMem : (output : N) ∈ generated := output.property
  obtain ⟨term, evaluate⟩ := Substructure.mem_closure_iff_exists_term.mp outputMem
  have onto : Function.Surjective (Set.rangeFactorization values) := Set.rangeFactorization_surjective
  let lifted := term.relabel (Function.surjInv onto)
  have liftedVal : lifted.realize values = (output : N) := by
    rw [Term.realize_relabel, ← evaluate]
    congr 1
    funext x
    exact congrArg Subtype.val (Function.rightInverse_surjInv onto x)
  refine allAvoided lifted ((realize_subst_output graph values lifted).mpr ?_)
  have global := (e.map_formula graph _).mpr present
  have mapped : e ∘ Sum.elim generators outputs = Sum.elim values (fun _ ↦ (output : N)) := by
    funext x
    cases x with
    | inl a => exact he (generators a)
    | inr i =>
      cases i
      exact he output
  rw [liftedVal]
  exact (congrArg graph.Realize mapped).mp global

end FirstOrder.Language.Theory
