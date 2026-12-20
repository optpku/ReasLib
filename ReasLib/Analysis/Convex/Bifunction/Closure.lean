/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure.Concave
public import ReasLib.Analysis.Convex.ProperFunctionOn.Jensen
public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.Bifunction.CoordinateProgram
public import ReasLib.Analysis.Convex.Bifunction
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.FunctionClosure.LinearPreimage
import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Analysis.Convex.LinearImage
import Mathlib.Tactic.FinCases

/-!
# Closure of convex and concave bifunctions

The graph function on concatenated coordinates defines properness,
closedness, and polyhedrality for a bifunction. Its convex or concave
closure induces the corresponding bifunction closure.

Closed proper bifunctions are fixed by graph closure. Closed improper
bifunctions take only infinite values, and the improper fixed points
are precisely the constant positive and negative infinity functions.

The Fenchel perturbation `(u, x) ↦ f x - g (A x + u)` has a closed convex
graph function when `f` is proper closed convex and `g` is proper closed concave.
-/

@[expose] public section

/-- A convex bifunction is proper when its graph function on `ℝ^(m + n)` is proper convex. -/
def ProperConvexBifunction {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConvexBifunction F ∧
    ERealFunction.ProperJensenConvex (bifunctionGraphFunction F)

/-- A concave bifunction is proper when its graph function on `ℝ^(m + n)` is proper concave. -/
def ProperConcaveBifunction {m n : ℕ} (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConcaveBifunction G ∧
    ERealFunction.ProperJensenConvex (fun z ↦ -bifunctionGraphFunction G z)

/-- A convex bifunction is closed when its graph function is closed convex on `ℝ^(m + n)`. -/
def ClosedConvexBifunction {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConvexBifunction F ∧ ERealFunction.ClosedConvexFunction (bifunctionGraphFunction F)

/-- A concave bifunction is closed when its graph function is closed concave on `ℝ^(m + n)`. -/
def ClosedConcaveBifunction {m n : ℕ} (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConcaveBifunction G ∧ LowerSemicontinuous (fun z ↦ -bifunctionGraphFunction G z)

/-- A convex bifunction is polyhedral when its graph function is polyhedral convex. -/
def PolyhedralConvexBifunction {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConvexBifunction F ∧ IsPolyhedralConvexFunction (m + n) (bifunctionGraphFunction F)

/-- A concave bifunction is polyhedral when the negative of its graph function is polyhedral
convex. -/
def PolyhedralConcaveBifunction {m n : ℕ} (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal) : Prop :=
  ConcaveBifunction G ∧
    IsPolyhedralConvexFunction (m + n) (fun z ↦ -bifunctionGraphFunction G z)

/-- The closure of a convex bifunction is the bifunction induced by the convex closure of its
graph function. -/
noncomputable def convexBifunctionClosure {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u x ↦ convexFunctionClosure (bifunctionGraphFunction F) (Fin.append u x)

/-- The closure of a concave bifunction is the bifunction induced by the concave closure of its
graph function. -/
noncomputable def concaveBifunctionClosure {m n : ℕ}
    (G : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u x ↦ concaveClosure (bifunctionGraphFunction G) (Fin.append u x)

namespace Bifunction

/-- Translating the parameter by `u` and subtracting the linear functional `ℓ`
from the decision objective preserves closed convexity of a coordinate bifunction. -/
theorem closedConvex_translateTilt {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (hF : ClosedConvexBifunction F)
    (u : Fin m → ℝ) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ClosedConvexBifunction (translateTilt F u ℓ) := by
  let projX : (Fin (m + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun z j => z (Fin.natAdd m j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fst := LinearMap.fst ℝ (Fin (m + n) → ℝ) ℝ
  let snd := LinearMap.snd ℝ (Fin (m + n) → ℝ) ℝ
  let shear := fst.prod (snd + ℓ.comp (projX.comp fst))
  let shift : (Fin (m + n) → ℝ) × ℝ := (Fin.append u 0, 0)
  let A := (AffineEquiv.constVAdd ℝ _ shift).toAffineMap.comp shear.toAffineMap
  have hA : Continuous A := A.continuous_of_finiteDimensional
  have hEpi : realEpigraph (bifunctionGraphFunction (translateTilt F u ℓ)) =
      A ⁻¹' realEpigraph (bifunctionGraphFunction F) := by
    ext p
    rcases p with ⟨z, t⟩
    change F (u + (fun i => z (Fin.castAdd n i))) (projX z) - (ℓ (projX z) : EReal) ≤
        (t : EReal) ↔
      F (fun i => (Fin.append u (0 : Fin n → ℝ) + z) (Fin.castAdd n i))
        (fun j => (Fin.append u (0 : Fin n → ℝ) + z) (Fin.natAdd m j)) ≤
        ((0 + (t + ℓ (projX z))) : ℝ)
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_add,
      EReal.coe_add]
    exact EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hConvex : Convex ℝ (realEpigraph (bifunctionGraphFunction F)) := by
    rw [← epigraph_univ_eq_realEpigraph]
    exact hF.1
  have hClosed := (lowerSemicontinuous_iff_isClosed_real_epigraph _).mp hF.2.2
  have hNewConvex : ConvexBifunction (translateTilt F u ℓ) := by
    unfold ConvexBifunction ConvexFunction ConvexFunctionOn
    rw [epigraph_univ_eq_realEpigraph, hEpi]
    exact hConvex.affine_preimage A
  refine ⟨hNewConvex, hNewConvex, (lowerSemicontinuous_iff_isClosed_real_epigraph _).mpr ?_⟩
  rw [hEpi]
  exact hClosed.preimage hA

/-- The Fenchel perturbation `(u, x) ↦ f x - g (A x + u)` has a closed convex graph function
when `f` is proper closed convex and `g` is proper closed concave. -/
theorem closedConvex_fenchelPerturbation {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (f : (Fin n → ℝ) → EReal) (g : (Fin m → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hg : ProperConvexFunctionOn Set.univ (fun y => -g y))
    (hg_closed : ClosedConcaveFunction g) :
    ClosedConvexBifunction (fun u x => f x - g (A x + u)) := by
  let projX : (Fin (m + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun z j => z (Fin.natAdd m j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projU : (Fin (m + n) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z i => z (Fin.castAdd n i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let argG := A.comp projX + projU
  have projX_append (u : Fin m → ℝ) (x : Fin n → ℝ) :
      projX (Fin.append u x) = x := by
    funext j
    simp [projX]
  have projU_append (u : Fin m → ℝ) (x : Fin n → ℝ) :
      projU (Fin.append u x) = u := by
    funext i
    simp [projU]
  have hX : Function.Surjective projX := fun x => ⟨Fin.append 0 x, projX_append 0 x⟩
  have hG : Function.Surjective argG := by
    intro u
    refine ⟨Fin.append u 0, ?_⟩
    simp [argG, projX_append, projU_append]
  let terms : Fin 2 → (Fin (m + n) → ℝ) → EReal :=
    fun i z => if i = 0 then f (projX z) else -g (argG z)
  have hClosedSum := closedConvexFunction_sum_of_closed (f := terms)
    (fun i => by
      fin_cases i
      · simpa [terms] using closedConvexFunction_precomp_linearMap projX hf_closed
      · simpa [terms] using
          closedConvexFunction_precomp_linearMap (g := fun y => -g y) argG hg_closed)
    (fun i => by
      fin_cases i
      · simpa [terms] using properConvexFunctionOn_precomp_linearMap_surjective projX hX hf
      · simpa [terms] using properConvexFunctionOn_precomp_linearMap_surjective argG hG hg)
  have hClosedGraph :
      ERealFunction.ClosedConvexFunction
        (bifunctionGraphFunction (fun u x => f x - g (A x + u))) := by
    unfold bifunctionGraphFunction
    simpa [terms, Fin.sum_univ_two, argG, projX, projU, sub_eq_add_neg] using hClosedSum
  exact ⟨hClosedGraph.1, hClosedGraph⟩

/-- A closed convex bifunction is fixed by graph closure if its graph never takes the value
negative infinity. -/
lemma convexClosure_eq_self_of_closed_of_graph_ne_bot
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F)
    (hGraphNeBot : ∀ z : Fin (m + n) → ℝ, bifunctionGraphFunction F z ≠ (⊥ : EReal)) :
    convexBifunctionClosure F = F := by
  funext u x
  have hClosure :
      convexFunctionClosure (bifunctionGraphFunction F) = bifunctionGraphFunction F := by
    exact
      (convexFunctionClosure_eq_of_closedConvexFunction
        (f := bifunctionGraphFunction F) hClosed.2 hGraphNeBot)
  simpa [convexBifunctionClosure, bifunctionGraphFunction] using
    congrFun hClosure (Fin.append u x)

/-- A closed proper convex bifunction is fixed by graph closure. -/
lemma convexClosure_eq_self_of_closed_proper
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F)
    (hProper : ProperConvexBifunction F) :
    convexBifunctionClosure F = F := by
  refine
    convexClosure_eq_self_of_closed_of_graph_ne_bot
      (F := F) hClosed ?_
  intro z
  exact hProper.2.1.1 z

/-- A closed concave bifunction is fixed by graph closure if its negated graph never takes
the value negative infinity. -/
lemma concaveClosure_eq_self_of_closed_of_neg_graph_ne_bot
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConcaveBifunction G)
    (hNegGraphNeBot :
      ∀ z : Fin (m + n) → ℝ, (-bifunctionGraphFunction G z) ≠ (⊥ : EReal)) :
    concaveBifunctionClosure G = G := by
  funext u x
  have hClosedNegGraph :
      ERealFunction.ClosedConvexFunction (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) := by
    exact ⟨hClosed.1, hClosed.2⟩
  have hClosure :
      convexFunctionClosure (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) =
        (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) := by
    exact
      (convexFunctionClosure_eq_of_closedConvexFunction
        (f := fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z)
        hClosedNegGraph hNegGraphNeBot)
  simpa [concaveBifunctionClosure, concaveClosure, convexFunctionClosure, bifunctionGraphFunction] using
    congrArg Neg.neg (congrFun hClosure (Fin.append u x))

/-- A closed proper concave bifunction is fixed by graph closure. -/
lemma concaveClosure_eq_self_of_closed_proper
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConcaveBifunction G)
    (hProper : ProperConcaveBifunction G) :
    concaveBifunctionClosure G = G := by
  refine
    concaveClosure_eq_self_of_closed_of_neg_graph_ne_bot
      (G := G) hClosed ?_
  intro z
  exact hProper.2.1.1 z

/-- Convex graph closure fixes the constant positive-infinity bifunction. -/
lemma convexClosure_eq_self_of_eq_const_top
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hTop : F = fun _ _ ↦ (⊤ : EReal)) :
    convexBifunctionClosure F = F := by
  subst F
  funext u x
  exact congrFun (convexFunctionClosure_const_top (n := m + n)) (Fin.append u x)

/-- Convex graph closure fixes the constant negative-infinity bifunction. -/
lemma convexClosure_eq_self_of_eq_const_bot
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hBot : F = fun _ _ ↦ (⊥ : EReal)) :
    convexBifunctionClosure F = F := by
  subst F
  funext u x
  have hClosure :
      convexFunctionClosure (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) =
        (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) :=
    convexFunctionClosure_eq_bot_of_exists_bot
      (f := fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) ⟨0, rfl⟩
  exact congrFun hClosure (Fin.append u x)

/-- The graph of a closed convex bifunction that fails properness is an improper convex
function on the whole coordinate space. -/
lemma improperConvexGraph_of_closed_not_proper
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F)
    (hNotProper : ¬ ProperConvexBifunction F) :
    ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) (bifunctionGraphFunction F) := by
  refine ⟨hClosed.1, ?_⟩
  intro hProperOn
  exact hNotProper ⟨hClosed.1,
    ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ _ hProperOn⟩

/-- Concave graph closure fixes the constant positive-infinity bifunction. -/
lemma concaveClosure_eq_self_of_eq_const_top
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hTop : G = fun _ _ ↦ (⊤ : EReal)) :
    concaveBifunctionClosure G = G := by
  subst G
  funext u x
  have hClosure :
      convexFunctionClosure (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) =
        (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) :=
    convexFunctionClosure_eq_bot_of_exists_bot
      (f := fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) ⟨0, rfl⟩
  -- Negating the constant `⊥` closure recovers the constant `⊤` bifunction.
  simpa [concaveBifunctionClosure, concaveClosure, bifunctionGraphFunction] using
    congrArg Neg.neg (congrFun hClosure (Fin.append u x))

/-- Concave graph closure fixes the constant negative-infinity bifunction. -/
lemma concaveClosure_eq_self_of_eq_const_bot
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hBot : G = fun _ _ ↦ (⊥ : EReal)) :
    concaveBifunctionClosure G = G := by
  subst G
  funext u x
  -- Negating the constant `⊤` closure recovers the constant `⊥` bifunction.
  simpa [concaveBifunctionClosure, concaveClosure, bifunctionGraphFunction] using
    congrArg Neg.neg (congrFun (convexFunctionClosure_const_top (n := m + n)) (Fin.append u x))

/-- The negated graph of a closed concave bifunction that fails properness is an improper
convex function on the whole coordinate space. -/
lemma improperNegGraph_of_closed_not_proper
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConcaveBifunction G)
    (hNotProper : ¬ ProperConcaveBifunction G) :
    ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
      (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) := by
  refine ⟨hClosed.1, ?_⟩
  intro hProperOn
  exact hNotProper ⟨hClosed.1,
    ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ _ hProperOn⟩

/-- The graph of a closed convex bifunction that fails properness takes only the
values `⊤` and `⊥`. -/
lemma convexGraph_values_top_or_bot_of_closed_not_proper
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F)
    (hNotProper : ¬ ProperConvexBifunction F) :
    ∀ z : Fin (m + n) → ℝ,
      bifunctionGraphFunction F z = (⊤ : EReal) ∨ bifunctionGraphFunction F z = (⊥ : EReal) := by
  have hImproperGraph :
      ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) (bifunctionGraphFunction F) :=
    improperConvexGraph_of_closed_not_proper
      (F := F) hClosed hNotProper
  -- Lower semicontinuity rules out finite values for an improper convex function.
  exact
    lowerSemicontinuous_improperConvexFunction_no_finite_values
      (f := bifunctionGraphFunction F) hImproperGraph hClosed.2.2

/-- The negated graph of a closed concave bifunction that fails properness takes only the
values `⊤` and `⊥`. -/
lemma negConcaveGraph_values_top_or_bot_of_closed_not_proper
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConcaveBifunction G)
    (hNotProper : ¬ ProperConcaveBifunction G) :
    ∀ z : Fin (m + n) → ℝ,
      (-bifunctionGraphFunction G z) = (⊤ : EReal) ∨
        (-bifunctionGraphFunction G z) = (⊥ : EReal) := by
  have hImproperNegGraph :
      ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) :=
    improperNegGraph_of_closed_not_proper
      (G := G) hClosed hNotProper
  -- Apply the same no-finite-values theorem to the negated graph function.
  exact
    lowerSemicontinuous_improperConvexFunction_no_finite_values
      (f := fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) hImproperNegGraph hClosed.2

/-- If the graph of a bifunction is improper convex on the whole coordinate space and
convex graph closure fixes the bifunction, it is constant `⊤` or constant `⊥`. -/
lemma improperConvexClosure_fixed_eq_const_top_or_bot
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hImproper :
      ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) (bifunctionGraphFunction F))
    (hFixed : convexBifunctionClosure F = F) :
    F = (fun _ _ ↦ (⊤ : EReal)) ∨ F = (fun _ _ ↦ (⊥ : EReal)) := by
  have hGraphFixed :
      convexFunctionClosure (bifunctionGraphFunction F) = bifunctionGraphFunction F := by
    funext z
    let u : Fin m → ℝ := fun i ↦ z (Fin.castAdd n i)
    let x : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
    have hz : Fin.append u x = z := Fin.append_castAdd_natAdd
    have hEval := congrFun (congrFun hFixed u) x
    -- Evaluate the bifunction fixed-point identity on the coordinates extracted from `z`.
    simpa [hz, convexBifunctionClosure, bifunctionGraphFunction] using hEval
  have hGraphConst :
      bifunctionGraphFunction F = (fun _ : Fin (m + n) → ℝ ↦ (⊤ : EReal)) ∨
        bifunctionGraphFunction F = (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) :=
    (closed_improperConvexFunction_eq_top_or_bot
      (n := m + n) (f := bifunctionGraphFunction F)).1 ⟨hGraphFixed, hImproper⟩
  rcases hGraphConst with hGraphTop | hGraphBot
  · left
    funext u x
    -- A constant graph function forces the original bifunction to be constant on every pair.
    simpa [bifunctionGraphFunction] using congrFun hGraphTop (Fin.append u x)
  · right
    funext u x
    -- The same graph evaluation recovers the constant `⊥` branch.
    simpa [bifunctionGraphFunction] using congrFun hGraphBot (Fin.append u x)

/-- If the negated graph of a bifunction is improper convex on the whole coordinate space
and concave graph closure fixes the bifunction, it is constant `⊤` or constant `⊥`. -/
lemma improperConcaveClosure_fixed_eq_const_top_or_bot
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hImproper :
      ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z))
    (hFixed : concaveBifunctionClosure G = G) :
    G = (fun _ _ ↦ (⊤ : EReal)) ∨ G = (fun _ _ ↦ (⊥ : EReal)) := by
  have hNegGraphFixed :
      convexFunctionClosure (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) =
        (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) := by
    funext z
    let u : Fin m → ℝ := fun i ↦ z (Fin.castAdd n i)
    let x : Fin n → ℝ := fun j ↦ z (Fin.natAdd m j)
    have hz : Fin.append u x = z := Fin.append_castAdd_natAdd
    have hEval := congrFun (congrFun hFixed u) x
    -- Negate the bifunction fixed-point identity to recover the graph-level convex closure.
    simpa [hz, concaveBifunctionClosure, concaveClosure,
      bifunctionGraphFunction] using congrArg Neg.neg hEval
  have hNegGraphConst :
      (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) =
          (fun _ : Fin (m + n) → ℝ ↦ (⊤ : EReal)) ∨
        (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) =
          (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) :=
    (closed_improperConvexFunction_eq_top_or_bot
      (n := m + n) (f := fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z)).1
      ⟨hNegGraphFixed, hImproper⟩
  rcases hNegGraphConst with hNegGraphTop | hNegGraphBot
  · right
    funext u x
    have hEval : -G u x = (⊤ : EReal) := by
      simpa [bifunctionGraphFunction] using congrFun hNegGraphTop (Fin.append u x)
    -- Negating the constant `⊤` graph value gives the constant `⊥` bifunction.
    simpa using congrArg Neg.neg hEval
  · left
    funext u x
    have hEval : -G u x = (⊥ : EReal) := by
      simpa [bifunctionGraphFunction] using congrFun hNegGraphBot (Fin.append u x)
    -- Negating the constant `⊥` graph value gives the constant `⊤` bifunction.
    simpa using congrArg Neg.neg hEval

/-- Convex graph closure changes a closed improper convex bifunction distinct from both
infinite constants. -/
lemma convexClosure_ne_self_of_closed_improper
    {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConvexBifunction F)
    (hNotProper : ¬ ProperConvexBifunction F)
    (hNotTop : F ≠ fun _ _ ↦ (⊤ : EReal))
    (hNotBot : F ≠ fun _ _ ↦ (⊥ : EReal)) :
    convexBifunctionClosure F ≠ F := by
  have hGraphValues :
      ∀ z : Fin (m + n) → ℝ,
        bifunctionGraphFunction F z = (⊤ : EReal) ∨ bifunctionGraphFunction F z = (⊥ : EReal) :=
    convexGraph_values_top_or_bot_of_closed_not_proper
      (F := F) hClosed hNotProper
  have hExistsTop : ∃ u x, F u x = (⊤ : EReal) := by
    by_contra hNoTop
    apply hNotBot
    funext u x
    -- If no point attains `⊤`, the pointwise `⊤`/`⊥` dichotomy forces the constant `⊥` branch.
    rcases hGraphValues (Fin.append u x) with hValTop | hValBot
    · exfalso
      exact hNoTop ⟨u, x, by simpa [bifunctionGraphFunction] using hValTop⟩
    · simpa [bifunctionGraphFunction] using hValBot
  have hExistsBot : ∃ u x, F u x = (⊥ : EReal) := by
    by_contra hNoBot
    apply hNotTop
    funext u x
    -- Dually, if no point attains `⊥`, then every value is forced to be `⊤`.
    rcases hGraphValues (Fin.append u x) with hValTop | hValBot
    · simpa [bifunctionGraphFunction] using hValTop
    · exfalso
      exact hNoBot ⟨u, x, by simpa [bifunctionGraphFunction] using hValBot⟩
  rcases hExistsTop with ⟨uTop, xTop, hTopVal⟩
  rcases hExistsBot with ⟨uBot, xBot, hBotVal⟩
  have hClosureBot :
      convexFunctionClosure (bifunctionGraphFunction F) =
        (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) :=
    convexFunctionClosure_eq_bot_of_exists_bot
      (f := bifunctionGraphFunction F)
      ⟨Fin.append uBot xBot, by simpa [bifunctionGraphFunction] using hBotVal⟩
  intro hFixed
  have hClosureAtTop : convexBifunctionClosure F uTop xTop = (⊥ : EReal) := by
    -- One `⊥` point forces the Chapter 2 closure to collapse to the constant `⊥` function.
    simpa [convexBifunctionClosure] using
      congrFun hClosureBot (Fin.append uTop xTop)
  have hFixedAtTop := congrFun (congrFun hFixed uTop) xTop
  have hBotEqTop : (⊥ : EReal) = (⊤ : EReal) := by
    -- Evaluate the supposed fixed-point identity at a point where the original bifunction is `⊤`.
    calc
      (⊥ : EReal) = convexBifunctionClosure F uTop xTop := hClosureAtTop.symm
      _ = F uTop xTop := hFixedAtTop
      _ = (⊤ : EReal) := hTopVal
  exact bot_ne_top hBotEqTop

/-- Concave graph closure changes a closed improper concave bifunction distinct from both
infinite constants. -/
lemma concaveClosure_ne_self_of_closed_improper
    {m n : ℕ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hClosed : ClosedConcaveBifunction G)
    (hNotProper : ¬ ProperConcaveBifunction G)
    (hNotTop : G ≠ fun _ _ ↦ (⊤ : EReal))
    (hNotBot : G ≠ fun _ _ ↦ (⊥ : EReal)) :
    concaveBifunctionClosure G ≠ G := by
  have hNegGraphValues :
      ∀ z : Fin (m + n) → ℝ,
        (-bifunctionGraphFunction G z) = (⊤ : EReal) ∨
          (-bifunctionGraphFunction G z) = (⊥ : EReal) :=
    negConcaveGraph_values_top_or_bot_of_closed_not_proper
      (G := G) hClosed hNotProper
  have hValues : ∀ u x, G u x = (⊤ : EReal) ∨ G u x = (⊥ : EReal) := by
    intro u x
    -- Negating the graph converts the Chapter 2 `⊤`/`⊥` dichotomy back to the original bifunction.
    rcases hNegGraphValues (Fin.append u x) with hNegTop | hNegBot
    · right
      have hEval : -G u x = (⊤ : EReal) := by
        simpa [bifunctionGraphFunction] using hNegTop
      simpa using congrArg Neg.neg hEval
    · left
      have hEval : -G u x = (⊥ : EReal) := by
        simpa [bifunctionGraphFunction] using hNegBot
      simpa using congrArg Neg.neg hEval
  have hExistsTop : ∃ u x, G u x = (⊤ : EReal) := by
    by_contra hNoTop
    apply hNotBot
    funext u x
    -- If the bifunction never attains `⊤`, the dichotomy above forces it to be constantly `⊥`.
    rcases hValues u x with hValTop | hValBot
    · exfalso
      exact hNoTop ⟨u, x, hValTop⟩
    · exact hValBot
  have hExistsBot : ∃ u x, G u x = (⊥ : EReal) := by
    by_contra hNoBot
    apply hNotTop
    funext u x
    -- If the bifunction never attains `⊥`, the same dichotomy forces the constant `⊤` branch.
    rcases hValues u x with hValTop | hValBot
    · exact hValTop
    · exfalso
      exact hNoBot ⟨u, x, hValBot⟩
  rcases hExistsTop with ⟨uTop, xTop, hTopVal⟩
  rcases hExistsBot with ⟨uBot, xBot, hBotVal⟩
  have hClosureBot :
      convexFunctionClosure (fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z) =
        (fun _ : Fin (m + n) → ℝ ↦ (⊥ : EReal)) :=
    convexFunctionClosure_eq_bot_of_exists_bot
      (f := fun z : Fin (m + n) → ℝ ↦ -bifunctionGraphFunction G z)
      ⟨Fin.append uTop xTop, by
        have hEval : -G uTop xTop = (⊥ : EReal) := by
          simpa using congrArg Neg.neg hTopVal
        simpa [bifunctionGraphFunction] using hEval⟩
  intro hFixed
  have hClosureAtBot : concaveBifunctionClosure G uBot xBot = (⊤ : EReal) := by
    -- After negation, the same one-point `⊥` witness forces the concave closure to be constant `⊤`.
    simpa [concaveBifunctionClosure, concaveClosure] using
      congrArg Neg.neg (congrFun hClosureBot (Fin.append uBot xBot))
  have hFixedAtBot := congrFun (congrFun hFixed uBot) xBot
  have hTopEqBot : (⊤ : EReal) = (⊥ : EReal) := by
    -- Evaluate the supposed fixed-point identity at a point where the original bifunction is `⊥`.
    calc
      (⊤ : EReal) = concaveBifunctionClosure G uBot xBot := hClosureAtBot.symm
      _ = G uBot xBot := hFixedAtBot
      _ = (⊥ : EReal) := hBotVal
  exact top_ne_bot hTopEqBot

end Bifunction

namespace Bifunction

/-- Swapping the two coordinate blocks and negating a properly concave bifunction
gives a properly convex bifunction. -/
theorem properConvex_inverse_of_properConcave
    {m n : Nat} (K : (Fin n → ℝ) → (Fin m → ℝ) → EReal)
    (hK_proper : ProperConcaveBifunction (m := n) (n := m) K) :
    ProperConvexBifunction (m := m) (n := n) (bifunctionInverse K) := by
  let swapCoords : (Fin (m + n) → ℝ) → (Fin (n + m) → ℝ) :=
    fun z => Fin.append (fun j : Fin n => z (Fin.natAdd m j))
      (fun i : Fin m => z (Fin.castAdd n i))
  have hInverseGraphConvex :
      ∀ ⦃x y : Fin (m + n) → ℝ⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        bifunctionGraphFunction (bifunctionInverse K) (a • x + b • y) ≤
          (a : EReal) * bifunctionGraphFunction (bifunctionInverse K) x +
            (b : EReal) * bifunctionGraphFunction (bifunctionInverse K) y := by
    -- The inverse graph is the negated original graph after swapping the `u` and `x`
    -- coordinates, so convexity transports through that linear reindexing.
    intro x y a b ha hb hab
    have hConv := hK_proper.2.2
      (x := swapCoords x) (y := swapCoords y) ha hb hab
    simpa [swapCoords, bifunctionGraphFunction, bifunctionInverse, Pi.add_apply, Pi.smul_apply]
      using hConv
  have hInverseGraphProper :
      ERealFunction.ProperJensenConvex
        (bifunctionGraphFunction (bifunctionInverse K)) := by
    refine ⟨?_, hInverseGraphConvex⟩
    constructor
    · intro z
      -- Excluding `⊤` from the original concave graph excludes `⊥` from the negated inverse graph.
      have hNoTop :
          bifunctionGraphFunction K (swapCoords z) ≠ (⊤ : EReal) :=
        fun hTop => hK_proper.2.1.1 (swapCoords z) (EReal.neg_eq_bot_iff.mpr hTop)
      simpa [swapCoords, bifunctionGraphFunction, bifunctionInverse, EReal.neg_eq_bot_iff]
        using hNoTop
    · rcases hK_proper.2.1.2 with ⟨z, hz⟩
      -- Reindex the original finite witness through the coordinate swap defining the inverse graph.
      have hzNeg : -bifunctionGraphFunction K z ≠ ⊤ := hz
      refine ⟨Fin.append (fun i : Fin m => z (Fin.natAdd n i))
        (fun j : Fin n => z (Fin.castAdd m j)), ?_⟩
      simpa [swapCoords, bifunctionGraphFunction, bifunctionInverse, EReal.neg_eq_top_iff] using hzNeg
  have hInverseGraphConvexOn :
      ConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ))
        (bifunctionGraphFunction (bifunctionInverse K)) :=
    (ERealFunction.properConvexFunctionOn_univ_of_properJensenConvex
      (f := bifunctionGraphFunction (bifunctionInverse K)) hInverseGraphProper).1
  refine ⟨?_, hInverseGraphProper⟩
  -- The graph convexity part of `ProperConvexBifunction` is exactly convexity on the full space.
  simpa [ConvexBifunction, ConvexFunction] using hInverseGraphConvexOn

end Bifunction
