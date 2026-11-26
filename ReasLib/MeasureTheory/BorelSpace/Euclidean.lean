module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import ReasLib.MeasureTheory.BorelSpace.Pi
import ReasLib.MeasureTheory.MeasurableSpace.Cardinality
import ReasLib.Order.Interval.Set.Exhaustion

namespace EuclideanSpace

open scoped Cardinal

/-- In positive dimension, real Euclidean space has a subset that is not Borel measurable. -/
public theorem exists_notMeasurableSet (n : ℕ) [Fact (0 < n)] :
    ∃ s : Set (EuclideanSpace ℝ (Fin n)), ¬ MeasurableSet s := by
  apply MeasurableSpace.exists_notMeasurableSet_of_countablyGenerated
  let i : Fin n := ⟨0, Fact.out⟩
  rw [← Cardinal.mk_real]
  refine Cardinal.mk_le_of_injective (f := EuclideanSpace.single i) ?_
  intro x y h
  simpa only [EuclideanSpace.single, PiLp.single_eq_same] using
    congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h

/-- In positive dimension, the Borel subsets of real Euclidean space are not closed under
arbitrary unions, so they do not form a topology. -/
public theorem not_forall_measurableSet_sUnion (n : ℕ) [Fact (0 < n)] :
    ¬ ∀ A : Set (Set (EuclideanSpace ℝ (Fin n))),
        (∀ s ∈ A, MeasurableSet s) → MeasurableSet (⋃₀ A) := by
  intro h
  obtain ⟨V, hV⟩ := exists_notMeasurableSet n
  apply hV
  have hUnion := h ((fun x ↦ {x}) '' V) (by
    rintro _ ⟨x, _, rfl⟩
    exact MeasurableSet.singleton x)
  rwa [Set.sUnion_image, Set.biUnion_of_singleton] at hUnion

/-- Real Euclidean space in positive dimension is uncountable, since placing a real number
in the first coordinate gives an injection from `ℝ`. -/
private theorem not_countable_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ Countable (EuclideanSpace ℝ (Fin n)) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hsingle : Function.Injective (EuclideanSpace.single i0 : ℝ → EuclideanSpace ℝ (Fin n)) := by
    intro x y hxy
    simpa only [EuclideanSpace.single, PiLp.single_eq_same] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) hxy
  exact hsingle.uncountable.not_countable

/-- In positive finite dimension, real Euclidean space and `ℝ`, each equipped with its Borel
σ-algebra, are measurably equivalent by the Borel Isomorphism Theorem. -/
@[expose] public noncomputable def measurableEquivReal {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable (by exact not_countable_of_pos hn)
    (by exact not_countable)

end EuclideanSpace

namespace Measurable

universe u

/-- For measurable Euclidean-valued maps `f` and `g` and a measurable real-valued map `h`,
the tuple consisting of their sum, their difference, the scalar multiple of `f` by `h`,
and the scalar multiple of `f` by the total real inverse of `h` is measurable. -/
public theorem euclidean_add_sub_smul_inv_smul
    {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}
    {h : Ω → ℝ} {f g : Ω → EuclideanSpace ℝ (Fin n)}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ (f ω + g ω, f ω - g ω, h ω • f ω, (h ω)⁻¹ • f ω) := by
  fun_prop

end Measurable

open Set MeasureTheory MeasurableSpace Metric TopologicalSpace

/-- The twelve choices of generating family for the Borel σ-algebra on `ℝⁿ`. -/
public inductive EuclideanBorelGenerator where
  /-- The class of open subsets of `ℝⁿ`. -/
  | openSets
  /-- The class of closed subsets of `ℝⁿ`. -/
  | closedSets
  /-- The class of compact subsets of `ℝⁿ`. -/
  | compactSets
  /-- The class of open balls with rational center and positive rational radius. -/
  | rationalOpenBalls
  /-- The class of open rectangles with rational endpoints. -/
  | rationalOpenRectangles
  /-- The class of closed rectangles with rational endpoints. -/
  | rationalClosedRectangles
  /-- The class of left-open right-closed rectangles with rational endpoints. -/
  | rationalLeftOpenRightClosedRectangles
  /-- The class of left-closed right-open rectangles with rational endpoints. -/
  | rationalLeftClosedRightOpenRectangles
  /-- The class of open lower orthants with rational upper endpoint. -/
  | rationalOpenLowerOrthants
  /-- The class of closed lower orthants with rational upper endpoint. -/
  | rationalClosedLowerOrthants
  /-- The class of open upper orthants with rational lower endpoint. -/
  | rationalOpenUpperOrthants
  /-- The class of closed upper orthants with rational lower endpoint. -/
  | rationalClosedUpperOrthants

namespace EuclideanBorelGenerator

/-- Whether the generator family is specified by rational centers and radii or by rational endpoints. -/
@[expose] public def IsRational : EuclideanBorelGenerator → Prop
  | .openSets => False
  | .closedSets => False
  | .compactSets => False
  | _ => True

/-- The set family selected in dimension `n` on `Fin n → ℝ`. In the rational-ball case,
the balls are taken in the Euclidean metric on `EuclideanSpace ℝ (Fin n)` and transported
along `EuclideanSpace.equiv`. -/
@[expose] public def family (n : ℕ) :
    EuclideanBorelGenerator → Set (Set (Fin n → ℝ))
  | .openSets => {s | IsOpen s}
  | .closedSets => {s | IsClosed s}
  | .compactSets => {s | IsCompact s}
  | .rationalOpenBalls =>
      let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
        (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
      {s | ∃ c : Fin n → ℚ, ∃ r : ℚ, 0 < r ∧
        s = e '' Metric.ball (e.symm (fun j ↦ (c j : ℝ))) (r : ℝ)}
  | .rationalOpenRectangles =>
      {s | ∃ a b : Fin n → ℚ, (∀ j, a j < b j) ∧
        s = {x | ∀ j, (a j : ℝ) < x j ∧ x j < (b j : ℝ)}}
  | .rationalClosedRectangles =>
      {s | ∃ a b : Fin n → ℚ, (∀ j, a j ≤ b j) ∧
        s = {x | ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ)}}
  | .rationalLeftOpenRightClosedRectangles =>
      {s | ∃ a b : Fin n → ℚ, (∀ j, a j < b j) ∧
        s = {x | ∀ j, (a j : ℝ) < x j ∧ x j ≤ (b j : ℝ)}}
  | .rationalLeftClosedRightOpenRectangles =>
      {s | ∃ a b : Fin n → ℚ, (∀ j, a j < b j) ∧
        s = {x | ∀ j, (a j : ℝ) ≤ x j ∧ x j < (b j : ℝ)}}
  | .rationalOpenLowerOrthants =>
      {s | ∃ b : Fin n → ℚ, s = {x | ∀ j, x j < (b j : ℝ)}}
  | .rationalClosedLowerOrthants =>
      {s | ∃ b : Fin n → ℚ, s = {x | ∀ j, x j ≤ (b j : ℝ)}}
  | .rationalOpenUpperOrthants =>
      {s | ∃ a : Fin n → ℚ, s = {x | ∀ j, (a j : ℝ) < x j}}
  | .rationalClosedUpperOrthants =>
      {s | ∃ a : Fin n → ℚ, s = {x | ∀ j, (a j : ℝ) ≤ x j}}

/-- A product family defined by one rational endpoint in each
coordinate is exactly the corresponding family of product boxes. -/
public lemma singleEndpointFamily_eq_pi (n : ℕ) (F : ℚ → Set ℝ) :
    {s : Set (Fin n → ℝ) | ∃ b : Fin n → ℚ, s = {x | ∀ j, x j ∈ F (b j)}} =
      Set.pi univ '' Set.pi univ
        (fun _ : Fin n => ⋃ q : ℚ, ({F q} : Set (Set ℝ))) := by
  classical
  -- Repackage the coordinatewise description as a genuine product of one-dimensional sets.
  ext s
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨fun j ↦ F (b j), ?_, ?_⟩
    · intro j _
      exact mem_iUnion.2 ⟨b j, by simp⟩
    · ext x
      simp
  · rintro ⟨t, ht, rfl⟩
    -- Extract the rational endpoint carried by each coordinate box.
    have hq : ∀ j : Fin n, ∃ q : ℚ, t j = F q := by
      intro j
      have : t j ∈ (⋃ q : ℚ, ({F q} : Set (Set ℝ))) := ht j (by simp)
      simpa [eq_comm] using this
    choose b hb using hq
    refine ⟨b, ?_⟩
    ext x
    simp [hb]

/-- A family defined by two strictly ordered rational endpoints in each coordinate
is exactly the corresponding family of product boxes. -/
public lemma strictEndpointFamily_eq_pi (n : ℕ) (F : ℚ → ℚ → Set ℝ) :
    {s : Set (Fin n → ℝ) |
        ∃ a b : Fin n → ℚ, (∀ j, a j < b j) ∧
          s = {x | ∀ j, x j ∈ F (a j) (b j)}} =
      Set.pi univ '' Set.pi univ
        (fun _ : Fin n =>
          ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({F a b} : Set (Set ℝ))) := by
  classical
  -- Repackage the coordinatewise interval family as a genuine product of intervals.
  ext s
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨fun j ↦ F (a j) (b j), ?_, ?_⟩
    · intro j _
      exact mem_iUnion.2 ⟨a j, mem_iUnion.2 ⟨b j, mem_iUnion.2 ⟨hab j, by simp⟩⟩⟩
    · ext x
      simp
  · rintro ⟨t, ht, rfl⟩
    -- Extract the two rational endpoints carried by each coordinate interval.
    have hq : ∀ j : Fin n, ∃ a b : ℚ, a < b ∧ t j = F a b := by
      intro j
      have : t j ∈
          (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({F a b} : Set (Set ℝ))) := ht j (by simp)
      simpa [eq_comm, exists_and_left, and_assoc] using this
    choose a b hab hb using hq
    refine ⟨a, b, hab, ?_⟩
    ext x
    simp [hb]

/-- A product family defined by two rational endpoints in each
coordinate, allowing degenerate intervals, is exactly the corresponding family of product boxes. -/
public lemma weakEndpointFamily_eq_pi (n : ℕ) (F : ℚ → ℚ → Set ℝ) :
    {s : Set (Fin n → ℝ) |
        ∃ a b : Fin n → ℚ, (∀ j, a j ≤ b j) ∧
          s = {x | ∀ j, x j ∈ F (a j) (b j)}} =
      Set.pi univ '' Set.pi univ
        (fun _ : Fin n =>
          ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a ≤ b), ({F a b} : Set (Set ℝ))) := by
  classical
  ext s
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨fun j ↦ F (a j) (b j), ?_, ?_⟩
    · intro j _
      exact mem_iUnion.2 ⟨a j, mem_iUnion.2 ⟨b j, mem_iUnion.2 ⟨hab j, by simp⟩⟩⟩
    · ext x
      simp
  · rintro ⟨t, ht, rfl⟩
    have hq : ∀ j : Fin n, ∃ a b : ℚ, a ≤ b ∧ t j = F a b := by
      intro j
      have : t j ∈
          (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a ≤ b), ({F a b} : Set (Set ℝ))) := ht j (by simp)
      simpa [eq_comm, exists_and_left, and_assoc] using this
    choose a b hab hb using hq
    refine ⟨a, b, hab, ?_⟩
    ext x
    simp [hb]

/-- If a countably spanning family generates the Borel σ-algebra on `ℝ`, its product boxes
generate the Borel σ-algebra on `Fin n → ℝ`. -/
private lemma borel_eq_generateFrom_pi_boxes (n : ℕ) (C : Set (Set ℝ))
    (hC : borel ℝ = MeasurableSpace.generateFrom C)
    (hspan : IsCountablySpanning C) :
    borel (Fin n → ℝ) =
      MeasurableSpace.generateFrom (Set.pi univ '' Set.pi univ (fun _ : Fin n => C)) := by
  -- Identify the product measurable space with the Borel `σ`-algebra on the finite product.
  rw [← BorelSpace.measurable_eq (α := Fin n → ℝ)]
  symm
  exact generateFrom_eq_pi
    (fun _ ↦ hC.symm.trans (BorelSpace.measurable_eq (α := ℝ)).symm)
    (fun _ ↦ hspan)

/-- Rational rays of the form `(-∞, q)` span `ℝ` countably. -/
private lemma rational_iio_isCountablySpanning :
    IsCountablySpanning (⋃ q : ℚ, ({Iio (q : ℝ)} : Set (Set ℝ))) := by
  -- The rays `(-∞, n)` already cover the line.
  refine ⟨fun n ↦ Iio (n : ℝ), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2 ⟨n, by simp⟩
  · ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.2 ⟨n, by simpa using hn⟩

/-- Rational rays of the form `(q, ∞)` span `ℝ` countably. -/
private lemma rational_ioi_isCountablySpanning :
    IsCountablySpanning (⋃ q : ℚ, ({Ioi (q : ℝ)} : Set (Set ℝ))) := by
  -- The rays `(-n, ∞)` already cover the line.
  refine ⟨fun n ↦ Ioi (-(n + 1 : ℝ)), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2 ⟨-(n + 1 : ℚ), by simp⟩
  · ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hmem : -(n : ℝ) < x := by
        have h' : -(n : ℝ) < x ∧ x < (n : ℝ) := by
          simpa [abs_lt] using hn
        exact h'.1
      exact mem_iUnion.2 ⟨n, by
        have hmem' : -((n + 1 : ℕ) : ℝ) < x := by
          have hlt : -((n + 1 : ℕ) : ℝ) < -(n : ℝ) := by
            norm_num
          exact hlt.trans hmem
        simpa [Nat.succ_eq_add_one] using hmem'⟩

/-- Rational rays of the form `[q, ∞)` span `ℝ` countably. -/
private lemma rational_ici_isCountablySpanning :
    IsCountablySpanning (⋃ q : ℚ, ({Ici (q : ℝ)} : Set (Set ℝ))) := by
  -- The rays `[-n, ∞)` already cover the line.
  refine ⟨fun n ↦ Ici (-(n + 1 : ℝ)), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2 ⟨-(n + 1 : ℚ), by simp⟩
  · ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hmem : -(n : ℝ) ≤ x := by
        have h' : -(n : ℝ) < x ∧ x < (n : ℝ) := by
          simpa [abs_lt] using hn
        exact h'.1.le
      exact mem_iUnion.2 ⟨n, by
        have hmem' : -((n + 1 : ℕ) : ℝ) ≤ x := by
          have hlt : -((n + 1 : ℕ) : ℝ) < -(n : ℝ) := by
            norm_num
          exact hlt.le.trans hmem
        simpa [Nat.succ_eq_add_one] using hmem'⟩

/-- Rational open intervals span `ℝ` countably. -/
private lemma rational_ioo_isCountablySpanning :
    IsCountablySpanning
      (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioo (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
  -- The intervals `(-n, n)` already cover the line.
  refine ⟨fun n ↦ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2
      ⟨-(n + 1 : ℚ), mem_iUnion.2 ⟨n + 1, mem_iUnion.2 ⟨by linarith, by simp⟩⟩⟩
  · ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hmem : x ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
        have h' : -(n : ℝ) < x ∧ x < (n : ℝ) := by
          simpa [abs_lt] using hn
        constructor
        · linarith
        · linarith
      exact mem_iUnion.2 ⟨n, hmem⟩

/-- Rational half-open intervals `(a, b]` span `ℝ` countably. -/
private lemma rational_ioc_isCountablySpanning :
    IsCountablySpanning
      (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioc (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
  -- The intervals `(-n, n]` already cover the line.
  refine ⟨fun n ↦ Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2
      ⟨-(n + 1 : ℚ), mem_iUnion.2 ⟨n + 1, mem_iUnion.2 ⟨by linarith, by simp⟩⟩⟩
  · ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hmem : x ∈ Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
        have h' : -(n : ℝ) < x ∧ x < (n : ℝ) := by
          simpa [abs_lt] using hn
        constructor
        · linarith
        · linarith
      exact mem_iUnion.2 ⟨n, hmem⟩

/-- Rational half-open intervals `[a, b)` span `ℝ` countably. -/
private lemma rational_ico_isCountablySpanning :
    IsCountablySpanning
      (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ico (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
  -- The intervals `[-n, n)` already cover the line.
  refine ⟨fun n ↦ Ico (-(n + 1 : ℝ)) (n + 1 : ℝ), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2
      ⟨-(n + 1 : ℚ), mem_iUnion.2 ⟨n + 1, mem_iUnion.2 ⟨by linarith, by simp⟩⟩⟩
  · ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have h' : -(n : ℝ) < x ∧ x < (n : ℝ) := by
        simpa [abs_lt] using hn
      have hmem : x ∈ Ico (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
        constructor
        · linarith
        · linarith
      exact mem_iUnion.2 ⟨n, hmem⟩

/-- A rational closed rectangle is the intersection of shrinking
left-open, right-closed rational rectangles. -/
private lemma closed_rectangle_eq_iInter_ioc_rectangles (n : ℕ) (a b : Fin n → ℚ) :
    {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ)} =
      ⋂ m : ℕ,
        {x : Fin n → ℝ |
          ∀ j, (a j : ℝ) - 1 / (m + 1 : ℝ) < x j ∧ x j ≤ (b j : ℝ)} := by
  -- Apply the one-dimensional approximation in each coordinate.
  ext x
  constructor
  · intro hx
    simp only [mem_iInter]
    intro m j
    constructor
    · have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by
        positivity
      linarith [(hx j).1, hpos]
    · exact (hx j).2
  · intro hx
    simp only [mem_iInter] at hx
    intro j
    have hxj : x j ∈ Icc (a j : ℝ) (b j : ℝ) := by
      simpa [Set.Icc_eq_iInter_Ioc_sub_inv_nat_succ, Set.mem_iInter] using
        (fun m : ℕ => hx m j)
    simpa using hxj

/-- A rational closed lower orthant is the union of expanding
left-open, right-closed rectangles. -/
private lemma closed_lower_orthant_eq_iUnion_ioc_rectangles (n : ℕ) (b : Fin n → ℚ) :
    {x : Fin n → ℝ | ∀ j, x j ≤ (b j : ℝ)} =
      ⋃ m : ℕ,
        {x : Fin n → ℝ | ∀ j, (b j : ℝ) - (m + 1 : ℝ) < x j ∧ x j ≤ (b j : ℝ)} := by
  -- Use the one-dimensional decomposition coordinatewise and synchronize the index by `sup`.
  ext x
  constructor
  · intro hx
    have hxj : ∀ j : Fin n, x j ∈ ⋃ m : ℕ, Ioc ((b j : ℝ) - (m + 1 : ℝ)) (b j : ℝ) := by
      intro j
      rw [← iic_eq_iUnion_ioc_expanding]
      exact hx j
    choose m hm using fun j => mem_iUnion.1 (hxj j)
    let M : ℕ := Finset.univ.sup m
    refine mem_iUnion.2 ⟨M, ?_⟩
    intro j
    have hmj := hm j
    have hle : m j ≤ M := by
      dsimp [M]
      exact Finset.le_sup (Finset.mem_univ j)
    constructor
    · have hshift :
          (b j : ℝ) - (M + 1 : ℝ) ≤ (b j : ℝ) - (m j + 1 : ℝ) := by
        have hle' : (m j : ℝ) + 1 ≤ (M : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ hle
        linarith
      exact lt_of_le_of_lt hshift hmj.1
    · exact hmj.2
  · intro hx
    rcases mem_iUnion.1 hx with ⟨m, hm⟩
    intro j
    exact (hm j).2

/-- A rational closed lower orthant is the union of expanding
closed rectangles. -/
private lemma closed_lower_orthant_eq_iUnion_closed_rectangles (n : ℕ) (b : Fin n → ℚ) :
    {x : Fin n → ℝ | ∀ j, x j ≤ (b j : ℝ)} =
      ⋃ m : ℕ,
        {x : Fin n → ℝ | ∀ j, (b j : ℝ) - (m + 1 : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ)} := by
  -- Use the one-dimensional closed-interval decomposition coordinatewise.
  ext x
  constructor
  · intro hx
    have hxj : ∀ j : Fin n, x j ∈ ⋃ m : ℕ, Icc ((b j : ℝ) - (m + 1 : ℝ)) (b j : ℝ) := by
      intro j
      rw [← Set.Iic_eq_iUnion_Icc_sub_nat_succ]
      exact hx j
    choose m hm using fun j => mem_iUnion.1 (hxj j)
    let M : ℕ := Finset.univ.sup m
    refine mem_iUnion.2 ⟨M, ?_⟩
    intro j
    have hmj := hm j
    have hle : m j ≤ M := by
      dsimp [M]
      exact Finset.le_sup (Finset.mem_univ j)
    constructor
    · have hshift :
          (b j : ℝ) - (M + 1 : ℝ) ≤ (b j : ℝ) - (m j + 1 : ℝ) := by
        have hle' : (m j : ℝ) + 1 ≤ (M : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ hle
        linarith
      exact hshift.trans hmj.1
    · exact hmj.2
  · intro hx
    rcases mem_iUnion.1 hx with ⟨m, hm⟩
    intro j
    exact (hm j).2

/-- A rational closed upper orthant is the union of expanding
left-closed, right-open rectangles. -/
private lemma closed_upper_orthant_eq_iUnion_ico_rectangles (n : ℕ) (a : Fin n → ℚ) :
    {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j} =
      ⋃ m : ℕ,
        {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j ∧ x j < (a j : ℝ) + (m + 1 : ℝ)} := by
  -- Use the one-dimensional upper-ray decomposition coordinatewise.
  ext x
  constructor
  · intro hx
    have hxj : ∀ j : Fin n, x j ∈ ⋃ m : ℕ, Ico (a j : ℝ) ((a j : ℝ) + (m + 1 : ℝ)) := by
      intro j
      rw [← Set.Ici_eq_iUnion_Ico_add_nat_succ]
      exact hx j
    choose m hm using fun j => mem_iUnion.1 (hxj j)
    let M : ℕ := Finset.univ.sup m
    refine mem_iUnion.2 ⟨M, ?_⟩
    intro j
    have hmj := hm j
    have hle : m j ≤ M := by
      dsimp [M]
      exact Finset.le_sup (Finset.mem_univ j)
    constructor
    · exact hmj.1
    · have hshift : (a j : ℝ) + (m j + 1 : ℝ) ≤ (a j : ℝ) + (M + 1 : ℝ) := by
        have hle' : (m j : ℝ) + 1 ≤ (M : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ hle
        linarith
      exact lt_of_lt_of_le hmj.2 hshift
  · intro hx
    rcases mem_iUnion.1 hx with ⟨m, hm⟩
    intro j
    exact (hm j).1

/-- Rational open balls form a topological basis on `ℝⁿ`. -/
private lemma rational_open_balls_isTopologicalBasis (n : ℕ) :
    IsTopologicalBasis (family n .rationalOpenBalls) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have h_dense : DenseRange (fun c : Fin n → ℚ ↦ e.symm (fun j ↦ (c j : ℝ))) := by
    exact DenseRange.comp
      e.symm.surjective.denseRange
      (DenseRange.piMap fun _ : Fin n ↦ Rat.denseRange_cast)
      e.symm.continuous
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s ⟨c, r, hr, rfl⟩
    exact (e.isOpen_image (s := Metric.ball (e.symm (fun j ↦ (c j : ℝ))) (r : ℝ))).2 isOpen_ball
  · intro x u hx hu
    let y : EuclideanSpace ℝ (Fin n) := e.symm x
    have hyu : y ∈ e ⁻¹' u := hx
    have hpre : IsOpen (e ⁻¹' u) := e.isOpen_preimage.mpr hu
    rcases Metric.mem_nhds_iff.1 (hpre.mem_nhds hyu) with ⟨ε, hε, hεu⟩
    have hquarter : 0 < ε / 4 := by
      positivity
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hquarter
    rcases Metric.denseRange_iff.1 h_dense y (q : ℝ)
        (show 0 < (q : ℝ) by exact_mod_cast hq0) with ⟨c, hyc⟩
    have hyc' : dist y (e.symm (fun j ↦ (c j : ℝ))) < q := by
      simpa [dist_comm] using hyc
    have hyc'' : dist (e.symm (fun j ↦ (c j : ℝ))) y < q := by
      simpa [dist_comm] using hyc'
    obtain ⟨r, hyr, hrq⟩ := exists_rat_btwn (lt_trans hyc' hqε)
    refine ⟨e '' Metric.ball (e.symm (fun j ↦ (c j : ℝ))) (r : ℝ), ⟨c, r, ?_, rfl⟩, ?_, ?_⟩
    · exact_mod_cast (lt_of_le_of_lt dist_nonneg hyr)
    · refine ⟨y, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_comm] using hyr
      · simpa [y, e] using e.apply_symm_apply x
    · intro z hz
      rcases hz with ⟨w, hw, rfl⟩
      have hwy : dist w y < ε := by
        have hdist : dist w y < (r : ℝ) + q := by
          exact lt_of_le_of_lt (dist_triangle w (e.symm (fun j ↦ (c j : ℝ))) y)
            (add_lt_add hw hyc'')
        linarith
      exact hεu (by simpa [Metric.mem_ball, dist_comm] using hwy)

/-- Every rational closed rectangle in `ℝⁿ` is compact. -/
private lemma rational_closed_rectangle_isCompact (n : ℕ) (a b : Fin n → ℚ) :
    IsCompact {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ)} := by
  -- Rewrite the rectangle as an order interval in the product order.
  have hset :
      {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ)} =
        Icc (fun j ↦ (a j : ℝ)) (fun j ↦ (b j : ℝ)) := by
    ext x
    constructor
    · intro hx
      constructor
      · intro j
        exact (hx j).1
      · intro j
        exact (hx j).2
    · intro hx j
      exact ⟨hx.1 j, hx.2 j⟩
  rw [hset]
  exact isCompact_Icc

/-- The open-set case of `family` is exactly the topology of open subsets
of `ℝⁿ`. -/
-- Proof sketch: unfold `family` at the `openSets` constructor.
public theorem family_openSets (n : ℕ) :
    family n .openSets = {s : Set (Fin n → ℝ) | IsOpen s} := by
  -- Unfolding the constructor gives the target family immediately.
  rfl

/-- Each of the twelve Euclidean generator families generates the Borel σ-algebra on
`Fin n → ℝ`. -/
-- Proof sketch: prove the open-set case from the definition of `borel`, then show each of the
-- other eleven generator classes yields the same generated measurable space by the standard
-- exhaustion and approximation arguments with rational balls and rational rectangles.
public theorem borel_eq_generateFrom (n : ℕ)
    (i : EuclideanBorelGenerator) :
    borel (Fin n → ℝ) = MeasurableSpace.generateFrom (family n i) := by
  -- First identify the coordinatewise product descriptions of the generator families.
  have h_open_lower_family :
      family n .rationalOpenLowerOrthants =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n => ⋃ q : ℚ, ({Iio (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi (n := n) (F := fun q ↦ Iio (q : ℝ))
  have h_closed_lower_family :
      family n .rationalClosedLowerOrthants =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n => ⋃ q : ℚ, ({Iic (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi (n := n) (F := fun q ↦ Iic (q : ℝ))
  have h_open_upper_family :
      family n .rationalOpenUpperOrthants =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n => ⋃ q : ℚ, ({Ioi (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi (n := n) (F := fun q ↦ Ioi (q : ℝ))
  have h_closed_upper_family :
      family n .rationalClosedUpperOrthants =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n => ⋃ q : ℚ, ({Ici (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi (n := n) (F := fun q ↦ Ici (q : ℝ))
  have h_open_rectangles_family :
      family n .rationalOpenRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n =>
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioo (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      strictEndpointFamily_eq_pi (n := n) (F := fun a b ↦ Ioo (a : ℝ) (b : ℝ))
  have h_ioc_rectangles_family :
      family n .rationalLeftOpenRightClosedRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n =>
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioc (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      strictEndpointFamily_eq_pi (n := n) (F := fun a b ↦ Ioc (a : ℝ) (b : ℝ))
  have h_ico_rectangles_family :
      family n .rationalLeftClosedRightOpenRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n =>
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ico (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      strictEndpointFamily_eq_pi (n := n) (F := fun a b ↦ Ico (a : ℝ) (b : ℝ))
  -- Next prove the product-generator cases directly from the one-dimensional theorems.
  have h_open_lower :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalOpenLowerOrthants) := by
    rw [h_open_lower_family]
    exact borel_eq_generateFrom_pi_boxes n
      (⋃ q : ℚ, ({Iio (q : ℝ)} : Set (Set ℝ)))
      Real.borel_eq_generateFrom_Iio_rat
      rational_iio_isCountablySpanning
  have h_closed_lower :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalClosedLowerOrthants) := by
    rw [h_closed_lower_family]
    exact borel_eq_generateFrom_pi_boxes n
      (⋃ q : ℚ, ({Iic (q : ℝ)} : Set (Set ℝ)))
      Real.borel_eq_generateFrom_Iic_rat
      Real.isCountablySpanning_Iic_rat
  have h_open_upper :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalOpenUpperOrthants) := by
    rw [h_open_upper_family]
    exact borel_eq_generateFrom_pi_boxes n
      (⋃ q : ℚ, ({Ioi (q : ℝ)} : Set (Set ℝ)))
      Real.borel_eq_generateFrom_Ioi_rat
      rational_ioi_isCountablySpanning
  have h_closed_upper :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalClosedUpperOrthants) := by
    rw [h_closed_upper_family]
    exact borel_eq_generateFrom_pi_boxes n
      (⋃ q : ℚ, ({Ici (q : ℝ)} : Set (Set ℝ)))
      Real.borel_eq_generateFrom_Ici_rat
      rational_ici_isCountablySpanning
  have h_open_rectangles :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalOpenRectangles) := by
    rw [h_open_rectangles_family]
    exact borel_eq_generateFrom_pi_boxes n
      (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioo (a : ℝ) (b : ℝ)} : Set (Set ℝ)))
      Real.borel_eq_generateFrom_Ioo_rat
      rational_ioo_isCountablySpanning
  have h_ioc_rectangles :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalLeftOpenRightClosedRectangles) := by
    have h_gen_le_borel :
        MeasurableSpace.generateFrom
            (family n .rationalLeftOpenRightClosedRectangles) ≤
          borel (Fin n → ℝ) := by
      -- Each `(a, b]` rectangle is an open-upper orthant intersected with a closed-lower orthant.
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, b, hab, rfl⟩
      have hopen :
          MeasurableSet[borel (Fin n → ℝ)] {x : Fin n → ℝ | ∀ j, (a j : ℝ) < x j} := by
        rw [h_open_upper]
        exact measurableSet_generateFrom ⟨a, rfl⟩
      have hclosed :
          MeasurableSet[borel (Fin n → ℝ)] {x : Fin n → ℝ | ∀ j, x j ≤ (b j : ℝ)} := by
        rw [h_closed_lower]
        exact measurableSet_generateFrom ⟨b, rfl⟩
      have hs :
          {x : Fin n → ℝ | ∀ j, (a j : ℝ) < x j ∧ x j ≤ (b j : ℝ)} =
            {x : Fin n → ℝ | ∀ j, (a j : ℝ) < x j} ∩
              {x : Fin n → ℝ | ∀ j, x j ≤ (b j : ℝ)} := by
        ext x
        constructor
        · intro hx
          exact ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩
        · rintro ⟨hx₁, hx₂⟩ j
          exact ⟨hx₁ j, hx₂ j⟩
      rw [hs]
      exact hopen.inter hclosed
    have h_borel_le_gen :
        borel (Fin n → ℝ) ≤
          MeasurableSpace.generateFrom
            (family n .rationalLeftOpenRightClosedRectangles) := by
      calc
        borel (Fin n → ℝ) =
            MeasurableSpace.generateFrom
              (family n .rationalClosedLowerOrthants) :=
          h_closed_lower
        _ ≤ MeasurableSpace.generateFrom
              (family n .rationalLeftOpenRightClosedRectangles) := by
          refine MeasurableSpace.generateFrom_le ?_
          rintro s ⟨b, rfl⟩
          rw [closed_lower_orthant_eq_iUnion_ioc_rectangles n b]
          refine MeasurableSet.iUnion ?_
          intro m
          apply measurableSet_generateFrom
          refine ⟨fun j ↦ b j - (m + 1 : ℚ), b, ?_, ?_⟩
          · intro j
            have hpos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
            linarith
          · ext x
            simp
    exact le_antisymm h_borel_le_gen h_gen_le_borel
  have h_ico_rectangles :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalLeftClosedRightOpenRectangles) := by
    have h_gen_le_borel :
        MeasurableSpace.generateFrom
            (family n .rationalLeftClosedRightOpenRectangles) ≤
          borel (Fin n → ℝ) := by
      -- Each `[a, b)` rectangle is a closed-upper orthant intersected with an open-lower orthant.
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, b, hab, rfl⟩
      have hclosed :
          MeasurableSet[borel (Fin n → ℝ)] {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j} := by
        rw [h_closed_upper]
        exact measurableSet_generateFrom ⟨a, rfl⟩
      have hopen :
          MeasurableSet[borel (Fin n → ℝ)] {x : Fin n → ℝ | ∀ j, x j < (b j : ℝ)} := by
        rw [h_open_lower]
        exact measurableSet_generateFrom ⟨b, rfl⟩
      have hs :
          {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j ∧ x j < (b j : ℝ)} =
            {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j} ∩
              {x : Fin n → ℝ | ∀ j, x j < (b j : ℝ)} := by
        ext x
        constructor
        · intro hx
          exact ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩
        · rintro ⟨hx₁, hx₂⟩ j
          exact ⟨hx₁ j, hx₂ j⟩
      rw [hs]
      exact hclosed.inter hopen
    have h_borel_le_gen :
        borel (Fin n → ℝ) ≤
          MeasurableSpace.generateFrom
            (family n .rationalLeftClosedRightOpenRectangles) := by
      calc
        borel (Fin n → ℝ) =
            MeasurableSpace.generateFrom
              (family n .rationalClosedUpperOrthants) :=
          h_closed_upper
        _ ≤ MeasurableSpace.generateFrom
              (family n .rationalLeftClosedRightOpenRectangles) := by
          refine MeasurableSpace.generateFrom_le ?_
          rintro s ⟨a, rfl⟩
          rw [closed_upper_orthant_eq_iUnion_ico_rectangles n a]
          refine MeasurableSet.iUnion ?_
          intro m
          apply measurableSet_generateFrom
          refine ⟨a, fun j ↦ a j + (m + 1 : ℚ), ?_, ?_⟩
          · intro j
            have hpos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
            linarith
          · ext x
            simp
    exact le_antisymm h_borel_le_gen h_gen_le_borel
  -- Then recover the remaining non-product generators from these stable cases.
  have h_closed_rectangles :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalClosedRectangles) := by
    have h_gen_le_borel :
        MeasurableSpace.generateFrom
            (family n .rationalClosedRectangles) ≤
          borel (Fin n → ℝ) := by
      -- Each closed rectangle is the intersection of a closed upper and a closed lower orthant.
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, b, hab, rfl⟩
      have hs :
          {x : Fin n → ℝ |
              ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ)} =
            {x : Fin n → ℝ |
              ∀ j, (a j : ℝ) ≤ x j} ∩
                {x : Fin n → ℝ | ∀ j, x j ≤ (b j : ℝ)} := by
        ext x
        constructor
        · intro hx
          exact ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩
        · rintro ⟨hx₁, hx₂⟩ j
          exact ⟨hx₁ j, hx₂ j⟩
      rw [hs]
      have hupper :
          MeasurableSet[borel (Fin n → ℝ)] {x : Fin n → ℝ | ∀ j, (a j : ℝ) ≤ x j} := by
        rw [h_closed_upper]
        exact measurableSet_generateFrom ⟨a, rfl⟩
      have hlower :
          MeasurableSet[borel (Fin n → ℝ)] {x : Fin n → ℝ | ∀ j, x j ≤ (b j : ℝ)} := by
        rw [h_closed_lower]
        exact measurableSet_generateFrom ⟨b, rfl⟩
      exact hupper.inter hlower
    have h_borel_le_gen :
        borel (Fin n → ℝ) ≤
          MeasurableSpace.generateFrom
            (family n .rationalClosedRectangles) := by
      calc
        borel (Fin n → ℝ) =
            MeasurableSpace.generateFrom
              (family n .rationalClosedLowerOrthants) :=
          h_closed_lower
        _ ≤ MeasurableSpace.generateFrom
              (family n .rationalClosedRectangles) := by
          refine MeasurableSpace.generateFrom_le ?_
          rintro s ⟨b, rfl⟩
          rw [closed_lower_orthant_eq_iUnion_closed_rectangles n b]
          refine MeasurableSet.iUnion ?_
          intro m
          apply measurableSet_generateFrom
          refine ⟨fun j ↦ b j - (m + 1 : ℚ), b, ?_, ?_⟩
          · intro j
            have hpos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
            linarith
          · ext x
            simp
    exact le_antisymm h_borel_le_gen h_gen_le_borel
  have h_compact :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .compactSets) := by
    have h_compact_le_borel :
        MeasurableSpace.generateFrom
            (family n .compactSets) ≤
          borel (Fin n → ℝ) := by
      -- Compact sets are closed in the Hausdorff space `ℝⁿ`, hence Borel.
      refine MeasurableSpace.generateFrom_le ?_
      intro s hs
      rw [← BorelSpace.measurable_eq (α := Fin n → ℝ)]
      exact hs.isClosed.measurableSet
    have h_borel_le_compact :
        borel (Fin n → ℝ) ≤
          MeasurableSpace.generateFrom
            (family n .compactSets) := by
      calc
        borel (Fin n → ℝ) =
            MeasurableSpace.generateFrom
              (family n .rationalClosedRectangles) :=
          h_closed_rectangles
        _ ≤ MeasurableSpace.generateFrom
              (family n .compactSets) := by
          apply MeasurableSpace.generateFrom_mono
          rintro s ⟨a, b, hab, rfl⟩
          simpa [family] using
            rational_closed_rectangle_isCompact n a b
    exact le_antisymm h_borel_le_compact h_compact_le_borel
  have h_open_balls :
      borel (Fin n → ℝ) =
        MeasurableSpace.generateFrom
          (family n .rationalOpenBalls) := by
    -- Rational balls form a countable topological basis of `ℝⁿ`.
    exact (rational_open_balls_isTopologicalBasis n).borel_eq_generateFrom
  -- Finish by selecting the pre-proved case corresponding to the chosen generator.
  cases i with
  | openSets =>
      -- This case is exactly the definition of the Borel `σ`-algebra.
      rw [family_openSets]
      rfl
  | closedSets =>
      -- Closed sets generate the same Borel `σ`-algebra by complements.
      simpa [family] using
        (borel_eq_generateFrom_isClosed (α := Fin n → ℝ))
  | compactSets =>
      exact h_compact
  | rationalOpenBalls =>
      exact h_open_balls
  | rationalOpenRectangles =>
      exact h_open_rectangles
  | rationalClosedRectangles =>
      exact h_closed_rectangles
  | rationalLeftOpenRightClosedRectangles =>
      exact h_ioc_rectangles
  | rationalLeftClosedRightOpenRectangles =>
      exact h_ico_rectangles
  | rationalOpenLowerOrthants =>
      exact h_open_lower
  | rationalClosedLowerOrthants =>
      exact h_closed_lower
  | rationalOpenUpperOrthants =>
      exact h_open_upper
  | rationalClosedUpperOrthants =>
      exact h_closed_upper

/-- If a Euclidean Borel generator family is a `π`-system, its generated Dynkin system
is the Dynkin system of the Borel `σ`-algebra. -/
private lemma dynkin_eq_of_isPiSystem
    {n : ℕ} {i : EuclideanBorelGenerator}
    (hpi : IsPiSystem (family n i)) :
    DynkinSystem.ofMeasurableSpace (borel (Fin n → ℝ)) =
      DynkinSystem.generate (family n i) := by
  simpa [borel_eq_generateFrom n i,
    DynkinSystem.ofMeasurableSpace_toMeasurableSpace] using
    congrArg DynkinSystem.ofMeasurableSpace (DynkinSystem.generateFrom_eq hpi)

/-- The nested-union presentation of rational open intervals agrees with
the direct existential set-builder presentation. -/
private lemma rational_Ioo_family :
    (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioo (a : ℝ) (b : ℝ)} : Set (Set ℝ))) =
      {S : Set ℝ | ∃ a b : ℚ, a < b ∧ S = Ioo (a : ℝ) (b : ℝ)} := by
  ext S
  simp

/-- The nested-union presentation of rational `(a, b]` intervals agrees
with the direct existential set-builder presentation. -/
private lemma rational_Ioc_family :
    (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioc (a : ℝ) (b : ℝ)} : Set (Set ℝ))) =
      {S : Set ℝ | ∃ a b : ℚ, a < b ∧ S = Ioc (a : ℝ) (b : ℝ)} := by
  ext S
  simp

/-- The nested-union presentation of rational `[a, b)` intervals agrees
with the direct existential set-builder presentation. -/
private lemma rational_Ico_family :
    (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ico (a : ℝ) (b : ℝ)} : Set (Set ℝ))) =
      {S : Set ℝ | ∃ a b : ℚ, a < b ∧ S = Ico (a : ℝ) (b : ℝ)} := by
  ext S
  simp

/-- The nested-union presentation of rational closed intervals agrees
with the direct existential set-builder presentation. -/
private lemma rational_Icc_family :
    (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a ≤ b), ({Icc (a : ℝ) (b : ℝ)} : Set (Set ℝ))) =
      {S : Set ℝ | ∃ a b : ℚ, a ≤ b ∧ S = Icc (a : ℝ) (b : ℝ)} := by
  ext S
  simp

/-- The rational lower-open orthant generator is a `π`-system. -/
private lemma isPiSystem_rationalOpenLowerOrthants (n : ℕ) :
    IsPiSystem (family n .rationalOpenLowerOrthants) := by
  have hfamily :
      family n .rationalOpenLowerOrthants =
        Set.pi univ '' Set.pi univ (fun _ : Fin n ↦ ⋃ q : ℚ, ({Iio (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi n (fun q ↦ Iio (q : ℝ))
  rw [hfamily]
  exact IsPiSystem.pi fun _ ↦ Real.isPiSystem_Iio_rat

/-- The rational lower-closed orthant generator is a `π`-system. -/
private lemma isPiSystem_rationalClosedLowerOrthants (n : ℕ) :
    IsPiSystem (family n .rationalClosedLowerOrthants) := by
  have hfamily :
      family n .rationalClosedLowerOrthants =
        Set.pi univ '' Set.pi univ (fun _ : Fin n ↦ ⋃ q : ℚ, ({Iic (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi n (fun q ↦ Iic (q : ℝ))
  rw [hfamily]
  exact IsPiSystem.pi fun _ ↦ Real.isPiSystem_Iic_rat

/-- The rational upper-open orthant generator is a `π`-system. -/
private lemma isPiSystem_rationalOpenUpperOrthants (n : ℕ) :
    IsPiSystem (family n .rationalOpenUpperOrthants) := by
  have hfamily :
      family n .rationalOpenUpperOrthants =
        Set.pi univ '' Set.pi univ (fun _ : Fin n ↦ ⋃ q : ℚ, ({Ioi (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi n (fun q ↦ Ioi (q : ℝ))
  rw [hfamily]
  exact IsPiSystem.pi fun _ ↦ Real.isPiSystem_Ioi_rat

/-- The rational upper-closed orthant generator is a `π`-system. -/
private lemma isPiSystem_rationalClosedUpperOrthants (n : ℕ) :
    IsPiSystem (family n .rationalClosedUpperOrthants) := by
  have hfamily :
      family n .rationalClosedUpperOrthants =
        Set.pi univ '' Set.pi univ (fun _ : Fin n ↦ ⋃ q : ℚ, ({Ici (q : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      singleEndpointFamily_eq_pi n (fun q ↦ Ici (q : ℝ))
  rw [hfamily]
  exact IsPiSystem.pi fun _ ↦ Real.isPiSystem_Ici_rat

/-- The rational open-rectangle generator is a `π`-system. -/
private lemma isPiSystem_rationalOpenRectangles (n : ℕ) :
    IsPiSystem (family n .rationalOpenRectangles) := by
  have hfamily :
      family n .rationalOpenRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n ↦
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioo (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      strictEndpointFamily_eq_pi n (fun a b ↦ Ioo (a : ℝ) (b : ℝ))
  rw [hfamily]
  refine IsPiSystem.pi fun _ ↦ ?_
  rw [rational_Ioo_family]
  simpa [eq_comm] using isPiSystem_Ioo ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)

/-- The rational left-open right-closed rectangle generator is a
`π`-system. -/
private lemma isPiSystem_rationalLeftOpenRightClosedRectangles (n : ℕ) :
    IsPiSystem (family n .rationalLeftOpenRightClosedRectangles) := by
  have hfamily :
      family n .rationalLeftOpenRightClosedRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n ↦
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ioc (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      strictEndpointFamily_eq_pi n (fun a b ↦ Ioc (a : ℝ) (b : ℝ))
  rw [hfamily]
  refine IsPiSystem.pi fun _ ↦ ?_
  rw [rational_Ioc_family]
  simpa [eq_comm] using isPiSystem_Ioc ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)

/-- The rational left-closed right-open rectangle generator is a
`π`-system. -/
private lemma isPiSystem_rationalLeftClosedRightOpenRectangles (n : ℕ) :
    IsPiSystem (family n .rationalLeftClosedRightOpenRectangles) := by
  have hfamily :
      family n .rationalLeftClosedRightOpenRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n ↦
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), ({Ico (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      strictEndpointFamily_eq_pi n (fun a b ↦ Ico (a : ℝ) (b : ℝ))
  rw [hfamily]
  refine IsPiSystem.pi fun _ ↦ ?_
  rw [rational_Ico_family]
  simpa [eq_comm] using isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)

/-- The rational closed-rectangle generator is a `π`-system once the
closed-rectangle case is stated with weak endpoint inequalities. -/
private lemma isPiSystem_rationalClosedRectangles (n : ℕ) :
    IsPiSystem (family n .rationalClosedRectangles) := by
  have hfamily :
      family n .rationalClosedRectangles =
        Set.pi univ '' Set.pi univ
          (fun _ : Fin n ↦
            ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a ≤ b), ({Icc (a : ℝ) (b : ℝ)} : Set (Set ℝ))) := by
    simpa [family] using
      weakEndpointFamily_eq_pi n (fun a b ↦ Icc (a : ℝ) (b : ℝ))
  rw [hfamily]
  refine IsPiSystem.pi fun _ ↦ ?_
  rw [rational_Icc_family]
  simpa [eq_comm] using isPiSystem_Icc ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)

/-- All Euclidean generator families except the rational open balls are
`π`-systems. -/
private lemma isPiSystem_of_ne_rationalOpenBalls (n : ℕ) :
    ∀ i : EuclideanBorelGenerator, i ≠ .rationalOpenBalls →
      IsPiSystem (family n i)
  | .openSets, _ => by simpa [family] using isPiSystem_isOpen
  | .closedSets, _ => by simpa [family] using isPiSystem_isClosed
  | .compactSets, _ => by
      intro s hs t ht hst
      simpa [family] using hs.inter ht
  | .rationalOpenBalls, hi => (hi rfl).elim
  | .rationalOpenRectangles, _ => isPiSystem_rationalOpenRectangles n
  | .rationalClosedRectangles, _ => isPiSystem_rationalClosedRectangles n
  | .rationalLeftOpenRightClosedRectangles, _ =>
      isPiSystem_rationalLeftOpenRightClosedRectangles n
  | .rationalLeftClosedRightOpenRectangles, _ =>
      isPiSystem_rationalLeftClosedRightOpenRectangles n
  | .rationalOpenLowerOrthants, _ => isPiSystem_rationalOpenLowerOrthants n
  | .rationalClosedLowerOrthants, _ => isPiSystem_rationalClosedLowerOrthants n
  | .rationalOpenUpperOrthants, _ => isPiSystem_rationalOpenUpperOrthants n
  | .rationalClosedUpperOrthants, _ => isPiSystem_rationalClosedUpperOrthants n

-- Proof sketch: choose two distinct rational centers on a nontrivial coordinate axis and equal
-- rational radii so that the two balls overlap without one containing the other; their
-- intersection is not itself a Euclidean open ball, so it cannot belong to the family.
set_option maxHeartbeats 600000 in
/-- In dimension at least two, open Euclidean balls with rational centers and positive
rational radii do not form a `π`-system. -/
public theorem not_isPiSystem_rationalOpenBalls {n : ℕ}
    (hn : 1 < n) :
    ¬ IsPiSystem (family n .rationalOpenBalls) := by
  let i0 : Fin n := ⟨0, lt_trans (by decide) hn⟩
  let i1 : Fin n := ⟨1, hn⟩
  have hi1_ne_i0 : i1 ≠ i0 := by
    intro h
    have : (1 : ℕ) = 0 := by
      simpa [i0, i1] using congrArg Fin.val h
    norm_num at this
  have hi0_ne_i1 : i0 ≠ i1 := fun h ↦ hi1_ne_i0 h.symm
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := eL.toHomeomorph
  let z : EuclideanSpace ℝ (Fin n) :=
    eL.symm (fun j ↦ if j = i0 then (0 : ℝ) else if j = i1 then 0 else 0)
  let u : EuclideanSpace ℝ (Fin n) :=
    eL.symm (fun j ↦ if j = i0 then (1 : ℝ) else if j = i1 then 0 else 0)
  let p : EuclideanSpace ℝ (Fin n) :=
    eL.symm (fun j ↦ if j = i0 then (1 / 2 : ℝ) else if j = i1 then 0 else 0)
  let q : EuclideanSpace ℝ (Fin n) :=
    eL.symm (fun j ↦ if j = i0 then (1 / 2 : ℝ) else if j = i1 then (3 / 4 : ℝ) else 0)
  let q' : EuclideanSpace ℝ (Fin n) :=
    eL.symm (fun j ↦ if j = i0 then (1 / 2 : ℝ) else if j = i1 then (-3 / 4 : ℝ) else 0)
  have dist_sq_two_coords (a0 a1 b0 b1 : ℝ) :
      dist (eL.symm (fun j ↦ if j = i0 then a0 else if j = i1 then a1 else 0))
          (eL.symm (fun j ↦ if j = i0 then b0 else if j = i1 then b1 else 0)) ^ 2 =
        dist a0 b0 ^ 2 + dist a1 b1 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hsum :
        ∑ j : Fin n,
          dist ((eL.symm (fun k ↦ if k = i0 then a0 else if k = i1 then a1 else 0)) j)
            ((eL.symm (fun k ↦ if k = i0 then b0 else if k = i1 then b1 else 0)) j) ^ 2 =
          ∑ j : Fin n,
            (if j = i0 then dist a0 b0 ^ 2 else if j = i1 then dist a1 b1 ^ 2 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hj0 : j = i0
      · subst hj0
        simp [eL]
      · by_cases hj1 : j = i1
        · subst hj1
          simp [eL, hi1_ne_i0]
        · simp [eL, hj0, hj1]
    rw [hsum]
    have hsubset : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := by
      intro j hj
      simp
    have hzero :
        ∀ j ∈ Finset.univ,
          j ∉ ({i0, i1} : Finset (Fin n)) →
            (if j = i0 then dist a0 b0 ^ 2 else if j = i1 then dist a1 b1 ^ 2 else 0) = 0 := by
      intro j hj hjnot
      simp at hjnot
      simp [hjnot.1, hjnot.2]
    have hsupport :
        (∑ j ∈ ({i0, i1} : Finset (Fin n)),
            if j = i0 then dist a0 b0 ^ 2 else if j = i1 then dist a1 b1 ^ 2 else 0) =
          ∑ j : Fin n,
            if j = i0 then dist a0 b0 ^ 2 else if j = i1 then dist a1 b1 ^ 2 else 0 := by
      simpa using Finset.sum_subset hsubset hzero
    rw [← hsupport, Finset.sum_pair hi0_ne_i1]
    simp [hi1_ne_i0]
  have hzu_formula (c : EuclideanSpace ℝ (Fin n)) :
      dist c z ^ 2 + dist c u ^ 2 = 2 * dist c p ^ 2 + 1 / 2 := by
    have hpoint :
        ∀ j : Fin n,
          dist (c j) 0 ^ 2 + dist (c j) (if j = i0 then (1 : ℝ) else 0) ^ 2 =
            2 * dist (c j) (if j = i0 then (1 / 2 : ℝ) else 0) ^ 2 +
              (if j = i0 then (1 / 2 : ℝ) else 0) := by
      intro j
      by_cases hj : j = i0
      · subst hj
        norm_num [Real.dist_eq]
        ring_nf
      · norm_num [Real.dist_eq, hj]
        ring_nf
    calc
      dist c z ^ 2 + dist c u ^ 2
          = ∑ j : Fin n,
              (dist (c j) 0 ^ 2 + dist (c j) (if j = i0 then (1 : ℝ) else 0) ^ 2) := by
            rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, ← Finset.sum_add_distrib]
            simp [z, u, eL]
      _ = ∑ j : Fin n,
              (2 * dist (c j) (if j = i0 then (1 / 2 : ℝ) else 0) ^ 2 +
                (if j = i0 then (1 / 2 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hpoint j]
      _ = 2 * dist c p ^ 2 + 1 / 2 := by
            rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum, Finset.sum_add_distrib]
            simp [p, eL]
  have hqq' (c : EuclideanSpace ℝ (Fin n)) :
      dist c q ^ 2 + dist c q' ^ 2 = 2 * dist c p ^ 2 + 9 / 8 := by
    have hpoint :
        ∀ j : Fin n,
          dist (c j) (if j = i0 then (1 / 2 : ℝ) else if j = i1 then (3 / 4 : ℝ) else 0) ^ 2 +
            dist (c j) (if j = i0 then (1 / 2 : ℝ) else if j = i1 then (-3 / 4 : ℝ) else 0) ^ 2 =
              2 * dist (c j) (if j = i0 then (1 / 2 : ℝ) else 0) ^ 2 +
                (if j = i1 then (9 / 8 : ℝ) else 0) := by
      intro j
      by_cases hj0 : j = i0
      · subst hj0
        simp [hi0_ne_i1]
        ring_nf
      · by_cases hj1 : j = i1
        · subst hj1
          norm_num [Real.dist_eq, hi1_ne_i0]
          ring_nf
        · norm_num [Real.dist_eq, hj0, hj1]
          ring_nf
    calc
      dist c q ^ 2 + dist c q' ^ 2
          = ∑ j : Fin n,
              (dist (c j) (if j = i0 then (1 / 2 : ℝ) else if j = i1 then (3 / 4 : ℝ) else 0) ^ 2 +
                dist (c j) (if j = i0 then (1 / 2 : ℝ) else if j = i1 then (-3 / 4 : ℝ) else 0) ^ 2) := by
            rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, ← Finset.sum_add_distrib]
            simp [q, q', eL]
      _ = ∑ j : Fin n,
              (2 * dist (c j) (if j = i0 then (1 / 2 : ℝ) else 0) ^ 2 +
                (if j = i1 then (9 / 8 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hpoint j]
      _ = 2 * dist c p ^ 2 + 9 / 8 := by
            rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum, Finset.sum_add_distrib]
            simp [p, eL]
  let s : Set (Fin n → ℝ) := e '' Metric.ball z 1
  let t : Set (Fin n → ℝ) := e '' Metric.ball u 1
  have hs : s ∈ family n .rationalOpenBalls := by
    refine ⟨fun j ↦ if j = i0 then (0 : ℚ) else if j = i1 then 0 else 0, 1, by norm_num, ?_⟩
    symm
    simp [s, z, e, eL]
  have ht : t ∈ family n .rationalOpenBalls := by
    refine ⟨fun j ↦ if j = i0 then (1 : ℚ) else if j = i1 then 0 else 0, 1, by norm_num, ?_⟩
    have hu_fun :
        (fun j ↦ ((if j = i0 then (1 : ℚ) else if j = i1 then 0 else 0 : ℚ) : ℝ)) =
          fun j ↦ if j = i0 then (1 : ℝ) else 0 := by
      funext j
      by_cases hj0 : j = i0
      · subst hj0
        simp
      · simp [hj0]
    have hu_center :
        e.symm (fun j ↦ ((if j = i0 then (1 : ℚ) else if j = i1 then 0 else 0 : ℚ) : ℝ)) =
          eL.symm (fun j ↦ if j = i0 then (1 : ℝ) else 0) := by
      simpa [e, eL] using congrArg e.toEquiv.symm hu_fun
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [hu_center]
      simpa [u, eL, hi0_ne_i1] using hy
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [hu_center] at hy
      simpa [u, eL, hi0_ne_i1] using hy
  have hpz : dist p z ^ 2 = (1 / 4 : ℝ) := by
    have hpz' := dist_sq_two_coords (1 / 2) 0 0 0
    norm_num [Real.dist_eq, hi1_ne_i0] at hpz'
    simpa [p, z, eL] using hpz'
  have hpu : dist p u ^ 2 = (1 / 4 : ℝ) := by
    have hpu' := dist_sq_two_coords (1 / 2) 0 1 0
    norm_num [Real.dist_eq, hi1_ne_i0] at hpu'
    simpa [p, u, eL] using hpu'
  have hqz : dist q z ^ 2 = (13 / 16 : ℝ) := by
    have hqz' := dist_sq_two_coords (1 / 2) (3 / 4) 0 0
    norm_num [Real.dist_eq, hi1_ne_i0] at hqz'
    simpa [q, z, eL] using hqz'
  have hqu : dist q u ^ 2 = (13 / 16 : ℝ) := by
    have hqu' := dist_sq_two_coords (1 / 2) (3 / 4) 1 0
    norm_num [Real.dist_eq, hi1_ne_i0] at hqu'
    simpa [q, u, eL] using hqu'
  have hqz' : dist q' z ^ 2 = (13 / 16 : ℝ) := by
    have hqz'' := dist_sq_two_coords (1 / 2) (-3 / 4) 0 0
    norm_num [q', z, eL, Real.dist_eq, hi1_ne_i0] at hqz''
    simpa [q', z, eL, neg_div] using hqz''
  have hqu' : dist q' u ^ 2 = (13 / 16 : ℝ) := by
    have hqu'' := dist_sq_two_coords (1 / 2) (-3 / 4) 1 0
    norm_num [q', u, eL, Real.dist_eq, hi1_ne_i0] at hqu''
    simpa [q', u, eL, neg_div] using hqu''
  have hzu_eq : dist z u ^ 2 = (1 : ℝ) := by
    have hzu' := dist_sq_two_coords 0 0 1 0
    norm_num [Real.dist_eq, hi1_ne_i0] at hzu'
    simpa [z, u, eL] using hzu'
  have hp_s_ball : p ∈ Metric.ball z 1 := by
    rw [Metric.mem_ball]
    have hpz_nonneg : 0 ≤ dist p z := dist_nonneg
    nlinarith
  have hp_t_ball : p ∈ Metric.ball u 1 := by
    rw [Metric.mem_ball]
    have hpu_nonneg : 0 ≤ dist p u := dist_nonneg
    nlinarith
  have hq_s_ball : q ∈ Metric.ball z 1 := by
    rw [Metric.mem_ball]
    have hqz_nonneg : 0 ≤ dist q z := dist_nonneg
    nlinarith
  have hq_t_ball : q ∈ Metric.ball u 1 := by
    rw [Metric.mem_ball]
    have hqu_nonneg : 0 ≤ dist q u := dist_nonneg
    nlinarith
  have hq'_s_ball : q' ∈ Metric.ball z 1 := by
    rw [Metric.mem_ball]
    have hqz'_nonneg : 0 ≤ dist q' z := dist_nonneg
    nlinarith
  have hq'_t_ball : q' ∈ Metric.ball u 1 := by
    rw [Metric.mem_ball]
    have hqu'_nonneg : 0 ≤ dist q' u := dist_nonneg
    nlinarith
  have hz_t_ball : z ∉ Metric.ball u 1 := by
    rw [Metric.mem_ball]
    have hzu_nonneg : 0 ≤ dist z u := dist_nonneg
    nlinarith
  have hu_s_ball : u ∉ Metric.ball z 1 := by
    rw [Metric.mem_ball]
    have huz_nonneg : 0 ≤ dist u z := dist_nonneg
    have huz : dist u z ^ 2 = (1 : ℝ) := by simpa [dist_comm] using hzu_eq
    nlinarith
  have hp_s : e p ∈ s := by
    exact ⟨p, hp_s_ball, rfl⟩
  have hp_t : e p ∈ t := by
    exact ⟨p, hp_t_ball, rfl⟩
  have hq_s : e q ∈ s := by
    exact ⟨q, hq_s_ball, rfl⟩
  have hq_t : e q ∈ t := by
    exact ⟨q, hq_t_ball, rfl⟩
  have hq'_s : e q' ∈ s := by
    exact ⟨q', hq'_s_ball, rfl⟩
  have hq'_t : e q' ∈ t := by
    exact ⟨q', hq'_t_ball, rfl⟩
  intro hpi
  have hst : s ∩ t ∈ family n .rationalOpenBalls :=
    hpi s hs t ht ⟨e p, hp_s, hp_t⟩
  rw [family] at hst
  rcases hst with ⟨c, r, hr, hst⟩
  let center : EuclideanSpace ℝ (Fin n) := eL.symm (fun j ↦ (c j : ℝ))
  have hballs : Metric.ball z 1 ∩ Metric.ball u 1 = Metric.ball center (r : ℝ) := by
    have hs_pre : e ⁻¹' s = Metric.ball z 1 := by
      simp [s]
    have ht_pre : e ⁻¹' t = Metric.ball u 1 := by
      simp [t]
    have hpre := congrArg (fun A : Set (Fin n → ℝ) ↦ e ⁻¹' A) hst
    change e ⁻¹' (s ∩ t) = e ⁻¹' (e '' Metric.ball center (r : ℝ)) at hpre
    rw [Set.preimage_inter, hs_pre, ht_pre, e.preimage_image] at hpre
    simpa [center] using hpre
  have hp_ball : p ∈ Metric.ball center (r : ℝ) := by
    have hp_st : p ∈ Metric.ball z 1 ∩ Metric.ball u 1 := ⟨hp_s_ball, hp_t_ball⟩
    rw [hballs] at hp_st
    exact hp_st
  have hq_ball : q ∈ Metric.ball center (r : ℝ) := by
    have hq_st : q ∈ Metric.ball z 1 ∩ Metric.ball u 1 := ⟨hq_s_ball, hq_t_ball⟩
    rw [hballs] at hq_st
    exact hq_st
  have hq'_ball : q' ∈ Metric.ball center (r : ℝ) := by
    have hq'_st : q' ∈ Metric.ball z 1 ∩ Metric.ball u 1 := ⟨hq'_s_ball, hq'_t_ball⟩
    rw [hballs] at hq'_st
    exact hq'_st
  have hz_ball : z ∉ Metric.ball center (r : ℝ) := by
    intro hz_ball
    have hz_st : z ∈ Metric.ball z 1 ∩ Metric.ball u 1 := by
      rw [hballs]
      exact hz_ball
    exact hz_t_ball hz_st.2
  have hu_ball : u ∉ Metric.ball center (r : ℝ) := by
    intro hu_ball
    have hu_st : u ∈ Metric.ball z 1 ∩ Metric.ball u 1 := by
      rw [hballs]
      exact hu_ball
    exact hu_s_ball hu_st.1
  have hq_lt : dist center q < (r : ℝ) := by
    simpa [Metric.mem_ball, dist_comm] using hq_ball
  have hq'_lt : dist center q' < (r : ℝ) := by
    simpa [Metric.mem_ball, dist_comm] using hq'_ball
  have hz_ge : (r : ℝ) ≤ dist center z := by
    exact le_of_not_gt (by simpa [Metric.mem_ball, dist_comm] using hz_ball)
  have hu_ge : (r : ℝ) ≤ dist center u := by
    exact le_of_not_gt (by simpa [Metric.mem_ball, dist_comm] using hu_ball)
  have hq_sq : dist center q ^ 2 < (r : ℝ) ^ 2 := by
    have hq_nonneg : 0 ≤ dist center q := dist_nonneg
    nlinarith
  have hq'_sq : dist center q' ^ 2 < (r : ℝ) ^ 2 := by
    have hq'_nonneg : 0 ≤ dist center q' := dist_nonneg
    nlinarith
  have hupper : dist center q ^ 2 + dist center q' ^ 2 < 2 * (r : ℝ) ^ 2 := by
    have hsum : dist center q ^ 2 + dist center q' ^ 2 < (r : ℝ) ^ 2 + (r : ℝ) ^ 2 :=
      add_lt_add hq_sq hq'_sq
    simpa [two_mul] using hsum
  have hz_sq : (r : ℝ) ^ 2 ≤ dist center z ^ 2 := by
    have hr_nonneg : 0 ≤ (r : ℝ) := by exact_mod_cast hr.le
    have hz_nonneg : 0 ≤ dist center z := dist_nonneg
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hr_nonneg, abs_of_nonneg hz_nonneg] using hz_ge)
  have hu_sq : (r : ℝ) ^ 2 ≤ dist center u ^ 2 := by
    have hr_nonneg : 0 ≤ (r : ℝ) := by exact_mod_cast hr.le
    have hu_nonneg : 0 ≤ dist center u := dist_nonneg
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hr_nonneg, abs_of_nonneg hu_nonneg] using hu_ge)
  have hlower : 2 * (r : ℝ) ^ 2 ≤ dist center z ^ 2 + dist center u ^ 2 := by
    have hsum : (r : ℝ) ^ 2 + (r : ℝ) ^ 2 ≤ dist center z ^ 2 + dist center u ^ 2 :=
      add_le_add hz_sq hu_sq
    simpa [two_mul] using hsum
  rw [hqq' center] at hupper
  rw [hzu_formula center] at hlower
  nlinarith

-- Proof sketch: apply Dynkin's `π`-`λ` theorem to a `π`-system that generates the Borel
-- `σ`-algebra.
/-- For every Euclidean Borel generator except the rational open balls, the Dynkin system it
generates is the Borel `σ`-algebra on `ℝⁿ`. -/
private lemma dynkin_eq_of_ne_rationalOpenBalls (n : ℕ) {i : EuclideanBorelGenerator}
    (hi : i ≠ .rationalOpenBalls) :
    DynkinSystem.ofMeasurableSpace (borel (Fin n → ℝ)) =
      DynkinSystem.generate (family n i) := by
  exact dynkin_eq_of_isPiSystem
    (isPiSystem_of_ne_rationalOpenBalls n i hi)

-- Proof sketch: for each family other than the rational open balls, closure under finite
-- intersections follows from the defining formulas. Borel generation and Dynkin's
-- `π`-`λ` theorem then identify the generated `λ`-system with the Borel
-- `σ`-algebra.
/-- In every finite dimension, each Euclidean Borel generator family other than rational open
balls is a `π`-system and generates the Dynkin system of the Borel `σ`-algebra. -/
public theorem isPiSystem_and_dynkin_eq (n : ℕ) :
    ∀ i : EuclideanBorelGenerator,
      i ≠ .rationalOpenBalls →
        IsPiSystem (family n i) ∧
          DynkinSystem.ofMeasurableSpace (borel (Fin n → ℝ)) =
            DynkinSystem.generate (family n i) := by
  intro i hi
  exact ⟨isPiSystem_of_ne_rationalOpenBalls n i hi,
    dynkin_eq_of_ne_rationalOpenBalls n hi⟩

/-- In dimension at least two, among the Euclidean Borel generators, exactly the
rational open balls fail to form a `π`-system. -/
public theorem isPiSystem_iff {n : ℕ} (hn : 1 < n)
    (i : EuclideanBorelGenerator) :
    IsPiSystem (family n i) ↔ i ≠ .rationalOpenBalls := by
  constructor
  · intro hi hi4
    subst hi4
    exact not_isPiSystem_rationalOpenBalls hn hi
  · intro hi
    exact isPiSystem_of_ne_rationalOpenBalls n i hi

-- Proof sketch: each rational generator family is the image of a countable parameter space of
-- rational endpoints or rational centers and radii.
/-- Every rational Euclidean Borel generator family is countable in every finite dimension. -/
public theorem countable_family (n : ℕ) {i : EuclideanBorelGenerator}
    (hi : i.IsRational) :
    (family n i).Countable := by
  cases i with
  | openSets => exact hi.elim
  | closedSets => exact hi.elim
  | compactSets => exact hi.elim
  | rationalOpenBalls =>
      let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
      let f : {p : (Fin n → ℚ) × ℚ // 0 < p.2} → Set (Fin n → ℝ) := fun p ↦
        e '' Metric.ball (e.symm (fun j ↦ (p.1.1 j : ℝ))) (p.1.2 : ℝ)
      simpa [family, Set.range, eq_comm, e, f, exists_prop] using
        Set.countable_range f
  | rationalOpenRectangles =>
      let f :
          {p : (Fin n → ℚ) × (Fin n → ℚ) // ∀ j, p.1 j < p.2 j} →
            Set (Fin n → ℝ) := fun p ↦
              {x | ∀ j, (p.1.1 j : ℝ) < x j ∧ x j < (p.1.2 j : ℝ)}
      simpa [family, Set.range, eq_comm, f, exists_prop] using
        Set.countable_range f
  | rationalClosedRectangles =>
      let f :
          {p : (Fin n → ℚ) × (Fin n → ℚ) // ∀ j, p.1 j ≤ p.2 j} →
            Set (Fin n → ℝ) := fun p ↦
              {x | ∀ j, (p.1.1 j : ℝ) ≤ x j ∧ x j ≤ (p.1.2 j : ℝ)}
      simpa [family, Set.range, eq_comm, f, exists_prop] using
        Set.countable_range f
  | rationalLeftOpenRightClosedRectangles =>
      let f :
          {p : (Fin n → ℚ) × (Fin n → ℚ) // ∀ j, p.1 j < p.2 j} →
            Set (Fin n → ℝ) := fun p ↦
              {x | ∀ j, (p.1.1 j : ℝ) < x j ∧ x j ≤ (p.1.2 j : ℝ)}
      simpa [family, Set.range, eq_comm, f, exists_prop] using
        Set.countable_range f
  | rationalLeftClosedRightOpenRectangles =>
      let f :
          {p : (Fin n → ℚ) × (Fin n → ℚ) // ∀ j, p.1 j < p.2 j} →
            Set (Fin n → ℝ) := fun p ↦
              {x | ∀ j, (p.1.1 j : ℝ) ≤ x j ∧ x j < (p.1.2 j : ℝ)}
      simpa [family, Set.range, eq_comm, f, exists_prop] using
        Set.countable_range f
  | rationalOpenLowerOrthants =>
      let f : (Fin n → ℚ) → Set (Fin n → ℝ) := fun b ↦ {x | ∀ j, x j < (b j : ℝ)}
      simpa [family, Set.range, eq_comm, f] using Set.countable_range f
  | rationalClosedLowerOrthants =>
      let f : (Fin n → ℚ) → Set (Fin n → ℝ) := fun b ↦ {x | ∀ j, x j ≤ (b j : ℝ)}
      simpa [family, Set.range, eq_comm, f] using Set.countable_range f
  | rationalOpenUpperOrthants =>
      let f : (Fin n → ℚ) → Set (Fin n → ℝ) := fun a ↦ {x | ∀ j, (a j : ℝ) < x j}
      simpa [family, Set.range, eq_comm, f] using Set.countable_range f
  | rationalClosedUpperOrthants =>
      let f : (Fin n → ℚ) → Set (Fin n → ℝ) := fun a ↦ {x | ∀ j, (a j : ℝ) ≤ x j}
      simpa [family, Set.range, eq_comm, f] using Set.countable_range f

end EuclideanBorelGenerator
