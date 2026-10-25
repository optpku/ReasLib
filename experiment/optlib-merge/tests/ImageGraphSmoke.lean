import ReasLib
import experiment.«optlib-merge».tests.ImageGraphRecovery
noncomputable section
open Set Topology Filter

-- A genuinely filter-level consumer, on arbitrary support sets and seminormed spaces.
example {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [NeBot l] (f : E → ℝ) (s : Set E) (hf : LowerSemicontinuous f)
    {x : ι → E} {g : ι → StrongDual ℝ E} {z : E} {p : StrongDual ℝ E}
    (hx : Tendsto x l (𝓝 z)) (hg : Tendsto g l (𝓝 p))
    (hs : ∀ᶠi in l, g i ∈ subdifferentialWithinAt f s (x i)) :
    p ∈ subdifferentialWithinAt f s z :=
  (isClosed_graph_subdifferentialWithinAt f s hf).mem_of_tendsto
    (hx.prodMk_nhds hg) hs

-- The empty support domain imposes no support inequality, including outside any base set.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) :
    {p : E × StrongDual ℝ E | p.2 ∈ subdifferentialWithinAt f ∅ p.1} = univ := by
  ext p
  simp only [mem_setOf_eq, mem_subdifferentialWithinAt, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, forall_const, mem_univ]

-- A base point outside s is legal; the affine support inequality still has its usual meaning.
example : (0 : ℝ) ∉ ({1} : Set ℝ) ∧
    (3 • ContinuousLinearMap.id ℝ ℝ) ∈
      subdifferentialWithinAt (fun x : ℝ => 3*x) {1} 0 := by
  constructor
  · norm_num
  · rw [mem_subdifferentialWithinAt]
    intro y hy
    have hy1 : y = 1 := hy
    subst y
    norm_num

-- Lower semicontinuity is substantive: an upward jump loses the zero support at the limit.
example (x : ℝ) (hx : x ≠ 0) :
    (0 : StrongDual ℝ ℝ) ∈ subdifferentialWithinAt (fun t : ℝ => if t = 0 then 1 else 0) univ x ∧
    (0 : StrongDual ℝ ℝ) ∉ subdifferentialWithinAt (fun t : ℝ => if t = 0 then 1 else 0) univ 0 := by
  constructor
  · rw [mem_subdifferentialWithinAt]
    intro y hy
    simp only [hx, if_false, ContinuousLinearMap.zero_apply, add_zero]
    split_ifs <;> norm_num
  · intro h
    have hh := (mem_subdifferentialWithinAt.mp h) 1 (mem_univ 1)
    norm_num at hh
