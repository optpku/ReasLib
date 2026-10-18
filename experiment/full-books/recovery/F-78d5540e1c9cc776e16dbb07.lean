import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_78d5540e1c9cc776e16dbb07






-- Declarations for this item will be appended below by the statement pipeline.

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

/- Lemma 14.1 is `source-facing`: its Chapter 14 content is the fixed-base one-block argmin
existence statement, and its generic minimization prerequisite is already owned upstream in
Chapter 2.

Domain sampling in the surrounding project identifies the relevant owner split:
- `core/canonical`: Chapter 2's `effective_domain` and
  `exists_isMinOn_on_compact` for lower-semicontinuous minimization on compact sets meeting the
  effective domain;
- `core/canonical`: Chapter 8's `unconstrained_problem_solutions` for global argmin sets;
- `core/canonical`: Chapter 14's `alternating_minimization_block_objective` for one-block
  objective slices;
- `bridge/view`: Mathlib's `continuous_update` and `LowerSemicontinuous.comp`, which transfer
  lower semicontinuity along the fixed-base block section `y ↦ Function.update xBar i y`;
- `bridge/view`: the source-facing fixed-base block argmin set at `xBar`, obtained by applying the
  Chapter 8 solution-set owner to `alternating_minimization_block_objective F xBar xBar i`.

The primitive data for the Chapter 14 statement are therefore the block objective together with
the source-facing fixed-base argmin set. The proof reduces the source-facing statement to the
compact-sublevel-set owner theorem from Chapter 2; there is no primitive properness field for the
block slice beyond the single witness supplied by `xBar ∈ effective_domain F`. -/

/-  The argmin set of the one-block alternating-minimization subproblem at `xBar` and block `i`.
This is the canonical Chapter 14 block objective specialized to the fixed-base case
`xNext = xBar`. -/

abbrev recovered_0
    (F : ((i : Fin p) → Ei i) → EReal) (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    Set (Ei i) :=
  unconstrained_problem_solutions (alternating_minimization_block_objective F xBar xBar i)

/-  Definitionally, the Chapter 14 fixed-base argmin set is the Chapter 8 unconstrained solution
set of the specialized one-block objective. -/

example : @recovered_0 = @_root_.alternating_minimization_argmin := rfl
#print axioms recovered_0

theorem recovered_1
    (F : ((i : Fin p) → Ei i) → EReal) (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    alternating_minimization_argmin F xBar i =
      unconstrained_problem_solutions (alternating_minimization_block_objective F xBar xBar i) := by
  first
  | exact _root_.alternating_minimization_argmin_def
  | exact _root_.alternating_minimization_argmin_def (F := F) (xBar := xBar) (i := i)
  | solve | apply _root_.alternating_minimization_argmin_def <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    {F : ((i : Fin p) → Ei i) → EReal} {xBar : (i : Fin p) → Ei i} {i : Fin p} {y : Ei i} :
    y ∈ alternating_minimization_argmin F xBar i ↔
      IsMinOn (alternating_minimization_block_objective F xBar xBar i) Set.univ y := by
  first
  | exact _root_.mem_alternating_minimization_argmin_iff
  | exact _root_.mem_alternating_minimization_argmin_iff (F := F) (xBar := xBar) (i := i) (y := y)
  | solve | apply _root_.mem_alternating_minimization_argmin_iff <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    {F : ((i : Fin p) → Ei i) → EReal} {xBar : (i : Fin p) → Ei i} {i : Fin p} {y : Ei i} :
    y ∈ alternating_minimization_argmin F xBar i ↔
      IsMinOn (fun yi ↦ F (Function.update xBar i yi)) Set.univ y := by
  first
  | exact _root_.mem_alternating_minimization_argmin_update_iff
  | exact _root_.mem_alternating_minimization_argmin_update_iff (F := F) (xBar := xBar) (i := i) (y := y)
  | solve | apply _root_.mem_alternating_minimization_argmin_update_iff <;> assumption

#print axioms recovered_3
section

variable [∀ i, PseudoMetricSpace (Ei i)]

/- Lemma 14.1 uses Chapter 2's compact minimization owner
`exists_isMinOn_on_compact` on a bounded real sublevel set of the fixed-block objective. -/
recall exists_isMinOn_on_compact

-- Proof sketch: the fixed-base slice `yi ↦ F (Function.update xBar i yi)` is the composition of
-- `F` with the continuous block-update section `yi ↦ Function.update xBar i yi`.
/-  Helper for Lemma 14.1: composing a lower-semicontinuous objective with the fixed-base block
update section preserves lower semicontinuity. -/

lemma recovered_4
    (F : ((i : Fin p) → Ei i) → EReal) (hF_closed : LowerSemicontinuous F)
    (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    LowerSemicontinuous (fun yi ↦ F (Function.update xBar i yi)) := by
  first
  | exact _root_.alternating_minimization_block_update_lowerSemicontinuous
  | exact _root_.alternating_minimization_block_update_lowerSemicontinuous (F := F) (hF_closed := hF_closed) (xBar := xBar) (i := i)
  | solve | apply _root_.alternating_minimization_block_update_lowerSemicontinuous <;> assumption

#print axioms recovered_4

lemma recovered_5
    (F : ((i : Fin p) → Ei i) → EReal)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (xBar : (i : Fin p) → Ei i) (i : Fin p) :
    ∀ α : ℝ, Bornology.IsBounded {yi | F (Function.update xBar i yi) ≤ (α : EReal)} := by
  first
  | exact _root_.alternating_minimization_block_real_sublevel_bounded
  | exact _root_.alternating_minimization_block_real_sublevel_bounded (F := F) (hlevel := hlevel) (xBar := xBar) (i := i)
  | solve | apply _root_.alternating_minimization_block_real_sublevel_bounded <;> assumption

#print axioms recovered_5

lemma recovered_6
    {E : Type*} {G : E → EReal} {a : EReal} {y : E}
    (hy : y ∈ {u | G u ≤ a}) (hmin : IsMinOn G {u | G u ≤ a} y) :
    IsMinOn G Set.univ y := by
  first
  | exact _root_.isMinOn_univ_of_isMinOn_real_sublevel
  | exact _root_.isMinOn_univ_of_isMinOn_real_sublevel (E := E) (G := G) (a := a) (y := y) (hy := hy) (hmin := hmin)
  | solve | apply _root_.isMinOn_univ_of_isMinOn_real_sublevel <;> assumption

#print axioms recovered_6
end

-- Proof sketch: if `F xBar = ⊥`, then the fixed-base slice attains the bottom value at `xBar i`,
-- so no competitor can be smaller.
/-  Helper for Lemma 14.1: if the base point has objective value `⊥`, then the current block
value already globally minimizes the fixed-base one-block slice. -/

lemma recovered_7
    (F : ((i : Fin p) → Ei i) → EReal)
    (xBar : (i : Fin p) → Ei i) (i : Fin p) (hbot : F xBar = ⊥) :
    IsMinOn (fun yi ↦ F (Function.update xBar i yi)) Set.univ (xBar i) := by
  first
  | exact _root_.alternating_minimization_block_bottom_base_isMinOn
  | exact _root_.alternating_minimization_block_bottom_base_isMinOn (F := F) (xBar := xBar) (i := i) (hbot := hbot)
  | solve | apply _root_.alternating_minimization_block_bottom_base_isMinOn <;> assumption

#print axioms recovered_7
section

variable [∀ i, PseudoMetricSpace (Ei i)]

-- Proof sketch: if `F xBar = ⊥`, then the witness `y = xBar i` already minimizes the fixed-block
-- objective globally. Otherwise `F xBar` is finite because `hxBar` rules out `⊤`, so the real
-- sublevel set `{y | G y ≤ F xBar}` of the fixed-block objective `G` is compact by lower
-- semicontinuity and boundedness. The witness `xBar i` lies in that compact set and in
-- `effective_domain G`, so `exists_isMinOn_on_compact` yields a minimizer on the sublevel set,
-- and points outside the set have strictly larger value.
/-  Lemma 14.1: for any base point `xBar` in the effective domain and any block index `i`, the
one-block alternating-minimization subproblem obtained by varying only block `i` has a minimizer.
-/

theorem recovered_8
    (F : ((i : Fin p) → Ei i) → EReal) (hF_closed : LowerSemicontinuous F)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (xBar : (i : Fin p) → Ei i) (hxBar : xBar ∈ effective_domain F) (i : Fin p)
    [ProperSpace (Ei i)] :
    (alternating_minimization_argmin F xBar i).Nonempty := by
  first
  | exact _root_.alternating_minimization_argmin_nonempty_of_mem_effective_domain
  | exact _root_.alternating_minimization_argmin_nonempty_of_mem_effective_domain (F := F) (hF_closed := hF_closed) (hlevel := hlevel) (xBar := xBar) (hxBar := hxBar) (i := i)
  | solve | apply _root_.alternating_minimization_argmin_nonempty_of_mem_effective_domain <;> assumption

#print axioms recovered_8
end

end



end Recovery_F_78d5540e1c9cc776e16dbb07
