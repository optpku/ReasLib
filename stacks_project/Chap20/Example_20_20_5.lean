/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Basis.Cover
public import ReasLib.Topology.Sheaves.ExtensionByInitial
public import stacks_project.Chap20.Lemma_20_20_3
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Data.PNat.Interval

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Limits Opposite Set TopCat TopologicalSpace Topology
open CategoryTheory.Sheaf (Γ ΓRes)
open Topology.WithLowerSet Topology.IsLowerSet

noncomputable section

local notation "X" => TopCat.of (WithLowerSet ℕ+)
local notation "AbSheaf" => TopCat.Sheaf AddCommGrpCat X

/- Domain-style sampling for Example 20.20.5:
- primary domain: sheaves on an Alexandrov lower-set chain and their restriction inverse systems;
- sampled canonical declarations in this domain:
  `WithLowerSet`,
  `TopCat.of`,
  `Sheaf.ΓRes`,
  `Functor.IsEquivalence`;
- best owner abstraction: the canonical lower-set space `X` together with the restriction functor
  `countableInitialSegmentSheafToInverseSystem : AbSheaf ⥤ (ℕ+)ᵒᵖ ⥤ AddCommGrpCat`;
- primitive-vs-derived split: the source-facing primitive data are the opens `U_n`; the compact
  open packaging, restriction morphisms, inverse system, and global-sections cone are derived API.

Layer triage:
- `source-facing`: the opens `U_n`, the classification of opens, and the cohomology statements;
- `core/canonical`: `X`, the lower-set topology API, and the functor-equivalence owner
  `Functor.IsEquivalence`;
- `bridge/view`: `countableInitialSegmentOpen`, `countableInitialSegmentCompactOpen`, and the
  inverse-system functor built from a sheaf by restricting to the chain `U_n`, together with the
  canonical cone from global sections to that inverse system.
-/

/-- The basic open subset `U_n = { i | i ≤ n }` in the countable initial-segment topology. -/
@[reducible] def countableInitialSegmentBasicOpen (n : ℕ+) :
    Set X :=
  ofLowerSet ⁻¹' Set.Iic n

-- Proof sketch: `U_n = Iic (toLowerSet n)` is a lower set, hence open in the canonical
-- Alexandrov lower-set topology on `WithLowerSet ℕ+`.
/-- Each finite initial segment `U_n` is open in the topology of Example 20.20.5. -/
theorem countableInitialSegmentBasicOpen_isOpen (n : ℕ+) :
    IsOpen (countableInitialSegmentBasicOpen n) := by
  exact isOpen_ofLowerSet_preimage.mpr (isLowerSet_Iic n)

theorem countableInitialSegmentBasicOpen_isCompact (n : ℕ+) :
    IsCompact (countableInitialSegmentBasicOpen n) := by
  exact Set.Finite.isCompact ((Set.finite_Iic n).preimage_embedding ofLowerSet.toEmbedding)

/-- The basic open `U_n` as an object of `Opens X` for the space of Example 20.20.5. -/
@[reducible] def countableInitialSegmentOpen (n : ℕ+) :
    Opens X :=
  ⟨countableInitialSegmentBasicOpen n, countableInitialSegmentBasicOpen_isOpen n⟩

/-- The basic open `U_n` as a compact open of the space from Example 20.20.5. -/
def countableInitialSegmentCompactOpen (n : ℕ+) :
    CompactOpens X :=
  ⟨⟨countableInitialSegmentBasicOpen n, countableInitialSegmentBasicOpen_isCompact n⟩,
    countableInitialSegmentBasicOpen_isOpen n⟩

-- Proof sketch: if `m ≤ n`, then every point with index at most `m` also has index at most `n`,
-- so `U_m ⊆ U_n`.
/-- The basic opens are nested in the same order as their indices. -/
theorem countableInitialSegmentOpen_mono {m n : ℕ+} (h : m ≤ n) :
    countableInitialSegmentOpen m ≤ countableInitialSegmentOpen n := by
  intro x hx
  exact le_trans hx h

theorem countableInitialSegmentBasicOpen_isTopologicalBasis :
    IsTopologicalBasis (Set.range countableInitialSegmentBasicOpen) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ by
      rcases hU with ⟨n, rfl⟩
      exact countableInitialSegmentBasicOpen_isOpen n)
    ?_
  intro x U hxU hU
  refine ⟨countableInitialSegmentBasicOpen (ofLowerSet x), ?_, ?_, ?_⟩
  · exact ⟨ofLowerSet x, rfl⟩
  · change x ≤ x
    simp
  · intro y hy
    exact (isOpen_iff_isLowerSet.mp hU) hy hxU

theorem countableInitialSegmentOpen_isBasis :
    Opens.IsBasis (Set.range countableInitialSegmentOpen) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  refine ⟨countableInitialSegmentOpen (ofLowerSet x), ?_, ?_, ?_⟩
  · exact ⟨ofLowerSet x, rfl⟩
  · change x ≤ x
    simp
  · intro y hy
    exact (isOpen_iff_isLowerSet.mp U.2) hy hx

theorem countableInitialSegmentOpen_injective :
    Function.Injective countableInitialSegmentOpen := by
  intro m n hmn
  apply le_antisymm
  · have hm : toLowerSet m ∈ (countableInitialSegmentOpen m : Set X) := by
      change m ≤ m
      exact le_rfl
    have hm' : toLowerSet m ∈ (countableInitialSegmentOpen n : Set X) := by
      simpa [hmn] using hm
    exact hm'
  · have hn : toLowerSet n ∈ (countableInitialSegmentOpen n : Set X) := by
      change n ≤ n
      exact le_rfl
    have hn' : toLowerSet n ∈ (countableInitialSegmentOpen m : Set X) := by
      simpa [hmn] using hn
    exact hn'

abbrev countableInitialSegmentBasis : Set (Opens X) :=
  Set.range countableInitialSegmentOpen

noncomputable def countableInitialSegmentBasisIndex
    (U : BasisOpen countableInitialSegmentBasis) : ℕ+ :=
  Classical.choose U.2

theorem countableInitialSegmentBasisIndex_spec
    (U : BasisOpen countableInitialSegmentBasis) :
    countableInitialSegmentOpen (countableInitialSegmentBasisIndex U) = U.obj :=
  Classical.choose_spec U.2

noncomputable def countableInitialSegmentBasisToPNat :
    BasisOpen countableInitialSegmentBasis ⥤ ℕ+ where
  obj U := countableInitialSegmentBasisIndex U
  map {U V} f :=
    homOfLE <| by
      have hx : toLowerSet (countableInitialSegmentBasisIndex U) ∈ (U.obj : Set X) := by
        rw [← countableInitialSegmentBasisIndex_spec U]
        change countableInitialSegmentBasisIndex U ≤ countableInitialSegmentBasisIndex U
        exact le_rfl
      have hx' : toLowerSet (countableInitialSegmentBasisIndex U) ∈ (V.obj : Set X) :=
        (leOfHom f.hom) hx
      rw [← countableInitialSegmentBasisIndex_spec V] at hx'
      exact hx'

abbrev pnatToCountableInitialSegmentBasis :
    ℕ+ ⥤ BasisOpen countableInitialSegmentBasis where
  obj n := ⟨countableInitialSegmentOpen n, ⟨n, rfl⟩⟩
  map f := ObjectProperty.homMk (homOfLE (countableInitialSegmentOpen_mono (leOfHom f)))

noncomputable def countableInitialSegmentBasisEquiv :
    BasisOpen countableInitialSegmentBasis ≌ ℕ+ where
  functor := countableInitialSegmentBasisToPNat
  inverse := pnatToCountableInitialSegmentBasis
  unitIso := NatIso.ofComponents
    (fun U ↦ eqToIso <| by
      apply ObjectProperty.FullSubcategory.ext
      exact (countableInitialSegmentBasisIndex_spec U).symm)
    fun {_ _} _ ↦ by
      subsingleton
  counitIso := NatIso.ofComponents
    (fun n ↦ eqToIso <| by
      apply countableInitialSegmentOpen_injective
      exact countableInitialSegmentBasisIndex_spec
        (pnatToCountableInitialSegmentBasis.obj n))
    fun {_ _} _ ↦ by
      subsingleton

theorem countableInitialSegmentOpen_le_of_mem
    {n : ℕ+} {U : Opens X}
    (hU : IsOpen (U : Set X)) (hx : toLowerSet n ∈ (U : Set X)) :
    countableInitialSegmentOpen n ≤ U := by
  intro y hy
  exact (isOpen_iff_isLowerSet.mp hU) hy hx

theorem countableInitialSegmentBasisCover_exists_self
    {U : BasisOpen countableInitialSegmentBasis}
    (𝒰 : BasisCover countableInitialSegmentBasis U) :
    ∃ i : 𝒰.ι, 𝒰.obj i = U := by
  let n := countableInitialSegmentBasisToPNat.obj U
  have hxU : toLowerSet n ∈ (U.obj : Set X) := by
    rw [← countableInitialSegmentBasisIndex_spec U]
    change toLowerSet n ≤ toLowerSet n
    exact le_rfl
  rw [𝒰.iUnion_eq] at hxU
  rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
  refine ⟨i, ?_⟩
  ext x
  constructor
  · intro hx
    exact (leOfHom (𝒰.hom i).hom) hx
  · intro hx
    have hle : countableInitialSegmentOpen n ≤ (𝒰.obj i).obj :=
      countableInitialSegmentOpen_le_of_mem (𝒰.obj i).obj.2 hxi
    have hx' := hx
    dsimp [n] at hx'
    rw [← countableInitialSegmentBasisIndex_spec U] at hx'
    exact hle hx'

instance countableInitialSegmentBasisInclusion_isContinuous :
    Functor.IsContinuous (basisOpenInclusion countableInitialSegmentBasis)
      (basisGrothendieckTopology countableInitialSegmentBasis)
      (Opens.grothendieckTopology X) := by
  infer_instance

noncomputable abbrev countableInitialSegmentBasisRestriction :
    AbSheaf ⥤
      BasisSiteSheaf AddCommGrpCat countableInitialSegmentBasis := by
  exact
    (basisOpenInclusion countableInitialSegmentBasis).sheafPushforwardContinuous
      AddCommGrpCat
      (basisGrothendieckTopology countableInitialSegmentBasis)
      (Opens.grothendieckTopology X)

noncomputable abbrev countableInitialSegmentBasisSiteToInverseSystem :
    BasisSiteSheaf AddCommGrpCat countableInitialSegmentBasis ⥤
      ((ℕ+)ᵒᵖ ⥤ AddCommGrpCat) :=
  sheafToPresheaf (basisGrothendieckTopology countableInitialSegmentBasis) AddCommGrpCat ⋙
    (countableInitialSegmentBasisEquiv.op).congrLeft.functor

instance countableInitialSegmentSpace_prespectral : PrespectralSpace X :=
  PrespectralSpace.of_isTopologicalBasis'
    countableInitialSegmentBasicOpen_isTopologicalBasis
    countableInitialSegmentBasicOpen_isCompact

instance countableInitialSegmentSpace_quasiSeparated :
    QuasiSeparatedSpace X :=
  QuasiSeparatedSpace.of_isTopologicalBasis
    countableInitialSegmentBasicOpen_isTopologicalBasis
    fun m n ↦ by
      rcases le_total m n with hmn | hnm
      · have hinter :
            countableInitialSegmentBasicOpen m ∩ countableInitialSegmentBasicOpen n =
              countableInitialSegmentBasicOpen m := by
          ext x
          constructor
          · intro hx
            exact hx.1
          · intro hx
            exact ⟨hx, le_trans hx (by simpa using hmn)⟩
        simpa [hinter] using countableInitialSegmentBasicOpen_isCompact m
      · have hinter :
            countableInitialSegmentBasicOpen m ∩ countableInitialSegmentBasicOpen n =
              countableInitialSegmentBasicOpen n := by
          ext x
          constructor
          · intro hx
            exact hx.2
          · intro hx
            exact ⟨le_trans hx (by simpa using hnm), hx⟩
        simpa [hinter] using countableInitialSegmentBasicOpen_isCompact n

/-- Example 20.20.5 (2), source-facing owner: restricting an abelian sheaf on `X` to the chain of
basic opens `U_n` gives the associated inverse system `n ↦ F(U_n)`. -/
@[stacks 0BX0]
def countableInitialSegmentSheafToInverseSystem :
    AbSheaf ⥤ ((ℕ+)ᵒᵖ ⥤ AddCommGrpCat) :=
  countableInitialSegmentBasisRestriction ⋙ countableInitialSegmentBasisSiteToInverseSystem

/-- The restriction morphism `F(U_m) ⟶ F(U_n)` for `U_n ⊆ U_m`. -/
abbrev countableInitialSegmentSectionsTransition
    (F : AbSheaf) {m n : ℕ+} (h : n ≤ m) :
    F.presheaf.obj (op (countableInitialSegmentOpen m)) ⟶
      F.presheaf.obj (op (countableInitialSegmentOpen n)) :=
  F.presheaf.map (homOfLE (countableInitialSegmentOpen_mono h)).op

-- Proof sketch: for the identity inequality `n ≤ n`, the inclusion `U_n ⊆ U_n` is the identity,
-- so the associated restriction morphism is the identity section map.

-- Proof sketch: the inclusion `U_n ⊆ U_ℓ` factors through `U_m` whenever `n ≤ m ≤ ℓ`, and the
-- presheaf restriction maps compose functorially along inclusions of opens.

-- Proof sketch: both routes around the square are the restriction from `X` to `U_n`, with the
-- left-bottom route factoring through the intermediate restriction from `X` to `U_m`; presheaf
-- functoriality identifies the resulting composites.

-- Proof sketch: the sheaf condition on the increasing cover `X = ⋃_n U_n` identifies compatible
-- families of sections on the chain with a unique global section on `X`.

section Cohomology

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [HasExt (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]

-- Proof sketch: classify the opens of the topology as `∅`, `X`, and the basic finite initial
-- segments `U_n`; arbitrary unions of basic opens are again either a basic open or all of `X`,
-- so no additional opens occur.

-- Proof sketch: translate abelian sheaves on this topology into inverse systems of abelian
-- groups using the previous limit description, then choose a short exact sequence of inverse
-- systems whose inverse limit is not exact; the corresponding long exact cohomology sequence
-- produces a sheaf with nonzero `H^1`.

-- Proof sketch: for a basic open `U_n`, the extension-by-zero sheaf
-- `j!ℤ[(countableInitialSegmentCompactOpen n).toOpens]`
-- is supported on a compact open chain segment; restriction to smaller basic opens stays in the
-- same class, so the higher global cohomology vanishes by the explicit calculation on this
-- one-dimensional inverse-system model.

end Cohomology

-- Proof sketch: the open sets `U_n = { i | i ≤ n }` cover `X`, but any finite subfamily has a
-- largest index `N` and therefore unions to `U_N`, which still misses every point `m > N`.

