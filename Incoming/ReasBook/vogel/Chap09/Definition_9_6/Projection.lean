/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection

/-!
# Euclidean projection onto a closed convex set

The nearest-point map takes values in the ambient real inner product space.
It realizes the distance infimum, satisfies the projection variational inequality,
is nonexpansive and continuous, and fixes every feasible point.
-/

universe u

/- vogel | Chap09.Definition_9_6 | ComputationalMethodsInverseProblems_Vogel_2002.Chap09.Definition_9_6.Projection
The Euclidean projection onto a nonempty closed convex set, viewed as a map from
the complete real inner product space to itself. -/
#check (_root_.Set.closedConvexProjection :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H), C.Nonempty → Set.ClosedConvex C → H → H)

/- Evaluation at `f` gives the chosen minimizer from
`exists_norm_eq_iInf_of_complete_convex`. -/
#check (_root_.Set.closedConvexProjection_apply :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f : H),
    Set.closedConvexProjection C hC_nonempty hC f =
      Classical.choose
        (exists_norm_eq_iInf_of_complete_convex hC_nonempty hC.isClosed.isComplete hC.convex f))

/- The projection of `f` onto `C` lies in `C`. -/
#check (_root_.Set.closedConvexProjection_mem :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f : H),
    Set.closedConvexProjection C hC_nonempty hC f ∈ C)

/- The projection minimizes `v ↦ ‖f - v‖` on `C`. -/
#check (_root_.Set.isMinOn_closedConvexProjection :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f : H),
    IsMinOn (fun v ↦ ‖f - v‖) C (Set.closedConvexProjection C hC_nonempty hC f))

/- The projection specification combines feasibility and distance minimization. -/
#check (_root_.Set.closedConvexProjection_spec :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f : H),
    Set.closedConvexProjection C hC_nonempty hC f ∈ C ∧
      IsMinOn (fun v ↦ ‖f - v‖) C (Set.closedConvexProjection C hC_nonempty hC f))

/- The distance to the projection realizes the infimum over `C`. -/
#check (_root_.Set.norm_sub_closedConvexProjection_eq_iInf :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f : H),
    ‖f - Set.closedConvexProjection C hC_nonempty hC f‖ = ⨅ w : C, ‖f - w‖)

/- A feasible distance minimizer on a closed convex set satisfies the projection
variational inequality against every point of the set. -/
#check (_root_.Set.ClosedConvex.inner_le_zero_of_isMinOn :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H), Set.ClosedConvex C → ∀ (f y : H),
    y ∈ C → IsMinOn (fun v ↦ ‖f - v‖) C y →
      ∀ w ∈ C, inner ℝ (f - y) (w - y) ≤ 0)

/- The projection satisfies the real inner product variational inequality
against every feasible test point. -/
#check (_root_.Set.inner_sub_closedConvexProjection_le_zero :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f w : H),
    w ∈ C → inner ℝ (f - Set.closedConvexProjection C hC_nonempty hC f)
      (w - Set.closedConvexProjection C hC_nonempty hC f) ≤ 0)

/- Any feasible distance minimizer agrees with the chosen projection. -/
#check (_root_.EuclideanProjection.eq_proj_of_mem_of_isMinOn :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f y : H),
    y ∈ C → IsMinOn (fun v ↦ ‖f - v‖) C y →
      Set.closedConvexProjection C hC_nonempty hC f = y)

/- For each `f`, exactly one point of `C` minimizes the distance to `f`. -/
#check (_root_.Set.existsUnique_isMinOn_norm_sub :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H), C.Nonempty → Set.ClosedConvex C → ∀ (f : H),
    ∃! y, y ∈ C ∧ IsMinOn (fun v ↦ ‖f - v‖) C y)

/- The projection onto a nonempty closed convex set is nonexpansive. -/
#check (_root_.Set.norm_closedConvexProjection_sub_le :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f g : H),
    ‖Set.closedConvexProjection C hC_nonempty hC f -
      Set.closedConvexProjection C hC_nonempty hC g‖ ≤ ‖f - g‖)

/- The projection onto a nonempty closed convex set is continuous. -/
#check (_root_.EuclideanProjection.continuous_proj :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C),
    Continuous (Set.closedConvexProjection C hC_nonempty hC))

/- Every feasible point is fixed by the projection. -/
#check (_root_.Set.closedConvexProjection_eq_self_of_mem :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) {f : H},
    f ∈ C → Set.closedConvexProjection C hC_nonempty hC f = f)

public section

namespace EuclideanProjection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Euclidean projection onto a nonempty closed convex set `C`, viewed as a map `H → H`. -/
@[expose] noncomputable def proj (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) :
    H → H :=
  Set.closedConvexProjection C hC_nonempty hC

/-- The Euclidean projection of `f` onto `C` lies in `C`. -/
theorem proj_mem (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C) (f : H) :
    proj C hC_nonempty hC f ∈ C :=
  Set.closedConvexProjection_mem C hC_nonempty hC f

/-- A feasible point is fixed by its Euclidean projection. -/
theorem proj_eq_self_of_mem (C : Set H) (hC_nonempty : C.Nonempty) (hC : Set.ClosedConvex C)
    {f : H} (hf : f ∈ C) :
    proj C hC_nonempty hC f = f :=
  Set.closedConvexProjection_eq_self_of_mem C hC_nonempty hC hf

end EuclideanProjection
