/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial
public import ReasLib.Topology.Sheaves.Types.Constant
public import stacks_project.Chap20.ExtensionByZeroConstantIntegerSheaf
public import stacks_project.Chap20.Lemma_20_20_6
public import Mathlib.Order.RelSeries
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.QuasiSeparated

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

noncomputable section

universe u

section

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-
Domain-style sampling for Lemma 20.20.3:
- primary domain: abelian sheaves on a topological space, their generation by finite sums of
  extension-by-zero constant sheaves, and finite filtrations by subobjects with controlled
  subquotients;
- sampled owner declarations:
  `CompactOpens`,
  `QuasiSeparatedSpace`,
  `j!ℤ[U]`,
  `RelSeries`,
  `Subobject.ofLE`,
  `cokernel`,
  `ShortComplex.ShortExact`;
- best owner abstractions:
  `CompactOpens X` for quasi-compact opens and `QuasiSeparatedSpace X` for their stability under
  binary intersections, together with the direct compact-open specialization
  `j!ℤ[U.toOpens]` of the lower-shriek constant integer sheaf notation `j!ℤ[U]`,
  `RelSeries` for finite filtrations of subobjects,
  `ShortComplex.ShortExact` for the exact-sequence condition on a quotient,
  the direct quotient `cokernel (Subobject.ofLE F₁ F₂ h)` for successive quotients of the
  filtration;
- source/core/bridge triage:
  `source-facing`: finite generation by finitely many quasi-compact local generators and the
  existence of a finite filtration with successive quotients of the specified form;
  `core/canonical`: the lower-shriek constant integer sheaf written as `j!ℤ[U]`,
  `ShortComplex.ShortExact`, and the direct cokernel quotient
  `cokernel (Subobject.ofLE F₁ F₂ h)`;
  `bridge/view`: the compact-open specialization `j!ℤ[U.toOpens]`.
- primitive data versus derived API: the opens `U`, `V`, the comparison maps, and the filtration
  step predicate on successive subquotients are genuine source-level data here; the finite chain
  itself should therefore use the canonical owner `RelSeries`, while the ambient coproduct object
  for finitely many generators is derived canonical data and should therefore use the finite
  coproduct owner directly rather than an arbitrary cofan witness. -/

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- Helper for Lemma 20.20.3: once the threshold stages and their adjacent witnesses are known,
they package directly into a finite relation series. This is the assembly step needed after the
source-proof normalization of the generator family. -/
private theorem relSeries_of_chain
    {α : Type u} {r : SetRel α α} {n : ℕ}
    (c : Fin (n + 1) → α)
    (hstep : ∀ i : Fin n, (c i.castSucc, c i.succ) ∈ r) :
    ∃ s : RelSeries r, s.head = c 0 ∧ s.last = c (Fin.last n) := by
  -- The data already match the `RelSeries` structure, so only the endpoint identifications remain.
  refine ⟨RelSeries.mk n c hstep, ?_⟩
  constructor <;> rfl

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- Helper for Lemma 20.20.3: on a subsingleton type, any two chosen endpoints are connected by
the singleton `RelSeries`. This handles the degenerate zero-object branch of the filtration. -/
private theorem relSeries_of_subsingleton
    {α : Type u} {r : SetRel α α} [Subsingleton α] (a b : α) :
    ∃ s : RelSeries r, s.head = a ∧ s.last = b := by
  -- The unique available point gives a one-term relation series, and both endpoints coincide.
  refine ⟨RelSeries.singleton r a, ?_⟩
  constructor
  · simp
  · simpa using (show a = b from Subsingleton.elim _ _)

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- Helper for Lemma 20.20.3: a single relation step already gives a two-term `RelSeries`. This
is the minimal packaging used once one threshold quotient has been identified. -/
private theorem relSeries_of_step
    {α : Type u} {r : SetRel α α} {a b : α} (hab : (a, b) ∈ r) :
    ∃ s : RelSeries r, s.head = a ∧ s.last = b := by
  -- Start with the singleton series at `a` and append the given relation step to `b`.
  refine ⟨(RelSeries.singleton r a).snoc b (by simpa using hab), ?_⟩
  constructor <;> simp

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- Helper for Lemma 20.20.3: after a verified prefix filtration ending at `b`, one more relation
step appends a new last stage `c`. This is the final assembly move for any threshold-by-threshold
construction. -/
private theorem relSeries_snoc_exists
    {α : Type u} {r : SetRel α α} {a b c : α}
    (s : RelSeries r) (hhead : s.head = a) (hlast : s.last = b) (hbc : (b, c) ∈ r) :
    ∃ t : RelSeries r, t.head = a ∧ t.last = c := by
  -- Append the last relation step to the existing chain and read off the endpoints by simp.
  refine ⟨s.snoc c (by simpa [hlast] using hbc), ?_⟩
  constructor
  · simpa [hhead]
  · simp

/-- Helper for Lemma 20.20.3: a top section of a sheaf over `Y` determines the unique morphism
from `constantIntegerSheaf Y` classified by that section. This packages the constant-generator
interface used later when the source proof has reduced to constant sections on compact opens. -/
private noncomputable def constantIntegerHomOfTopSection
    (Y : TopCat.{u}) [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
    (G : Y.Sheaf AddCommGrpCat.{u})
    (s : G.1.obj (Opposite.op (⊤ : Opens Y))) :
    constantIntegerSheaf Y ⟶ G :=
  (constantIntegerSheaf_hom_equiv_top_section Y G).symm s

/-- Helper for Lemma 20.20.3: `constantIntegerHomOfTopSection` is inverse to the top-section
classification equivalence. This is the rewrite used when a constant-piece refinement is converted
back into a generator morphism. -/
private theorem constantIntegerHomOfTopSection_spec
    (Y : TopCat.{u}) [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
    (G : Y.Sheaf AddCommGrpCat.{u})
    (s : G.1.obj (Opposite.op (⊤ : Opens Y))) :
    constantIntegerSheaf_hom_equiv_top_section Y G
        (constantIntegerHomOfTopSection (Y := Y) G s) = s := by
  -- Unfold the chosen inverse and cancel the top-section classification equivalence.
  simp [constantIntegerHomOfTopSection]

/-- Helper for Lemma 20.20.3: a locally constant integer-valued function on a compact space takes
only finitely many values. This is the finite-range input for the fiber-by-fiber refinement route
in the source proof. -/
private theorem locallyConstantIntegerRangeFinite
    {Y : TopCat.{u}} [CompactSpace Y] (ℓ : LocallyConstant Y (ULift ℤ)) :
    Set.Finite (Set.range ℓ) := by
  -- The compact-domain hypothesis is exactly the standard finiteness input for locally constant
  -- functions.
  simpa using ℓ.range_finite

/-- Helper for Lemma 20.20.3: the subtype of a compact open inherits the canonical compact-space
instance. This is the local compactness input used when a generator is normalized over its support.
-/
private theorem compactSpaceOfCompactOpen (U : CompactOpens X) :
    CompactSpace ↥(U.toOpens) := by
  -- Reinterpret the compactness of `U` as a `CompactSpace` structure on its subtype.
  exact isCompact_iff_compactSpace.mp U.isCompact

/-- Helper for Lemma 20.20.3: a value fiber of a locally constant integer-valued function on a
compact open support is again a compact open of the ambient space lying under that support. -/
private theorem fiberCompactOpenUnderLocallyConstantValue
    (U : CompactOpens X) (ℓ : LocallyConstant U.toOpens (ULift ℤ)) (z : ULift ℤ) :
    ∃ W : CompactOpens X, W ≤ U ∧ ∀ x : U.toOpens, x.1 ∈ (W : Set X) ↔ ℓ x = z := by
  -- First package the fiber as a compact open inside the open subspace `U`.
  letI : CompactSpace ↥(U.toOpens) := compactSpaceOfCompactOpen (X := X) U
  let hFiber : IsClopen {x : U.toOpens | ℓ x = z} :=
    ℓ.isLocallyConstant.isClopen_fiber z
  let Wsub : CompactOpens U.toOpens :=
    ⟨⟨{x : U.toOpens | ℓ x = z}, hFiber.1.isCompact⟩, hFiber.2⟩
  let W : CompactOpens X :=
    Wsub.map (TopCat.Opens.Subspace.inclusion U.toOpens) continuous_subtype_val
      U.toOpens.isOpenEmbedding.isOpenMap
  -- Then map that compact open along the open embedding into `X` and read off the fiber equation.
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    rw [← SetLike.mem_coe, CompactOpens.coe_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact y.property
  · intro x
    constructor
    · intro hx
      rw [CompactOpens.coe_map] at hx
      rcases hx with ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      have hyFiber : ℓ y = z := by
        exact hy
      simpa [hxy] using hyFiber
    · intro hx
      rw [CompactOpens.coe_map]
      refine ⟨x, ?_, rfl⟩
      exact hx

-- Proof sketch: rewrite finite generation of the subsheaf as an epimorphism from a finite
-- coproduct of sheaves `j!ℤ[(U i).toOpens]` with quasi-compact `U i`, refine the
-- generators by finite intersections so the local integer sections satisfy the gcd condition from
-- the Stacks Project proof, and then filter by the allowed integer values. Each successive quotient
-- is generated by one integer over a quasi-compact union, and its kernel is generated by the same
-- integer over a quasi-compact open, yielding the displayed short exact sequence for the direct
-- quotient `cokernel (Subobject.ofLE Fᵢ Fᵢ₊₁ h)`.

section

variable (F : Subobject (constantIntegerSheaf X))

local notation "UnderlyingSubsheaf" =>
  Subobject (Subobject.underlying.obj F)

end

end
