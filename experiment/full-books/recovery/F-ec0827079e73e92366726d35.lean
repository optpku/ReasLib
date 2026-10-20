import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_13
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_4
import ReasLib.Analysis.Convex.QuadraticConjugate
import ReasLib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Matrix.QuadraticAffine
import ReasLib.Data.EReal.Function
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ec0827079e73e92366726d35



                                                                               

universe u

noncomputable section

open Matrix
open Matrix.PosDef

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

                                                                                               

def recovered_0
    (A : Matrix (Fin n) (Fin n) ℝ) (b : E) : Set E :=
  {y | y - b ∈ LinearMap.range A.toEuclideanLin}

                                                                                             
                       

example : @recovered_0 = (by first | exact @_root_.quadratic_affine_range | (apply _root_.quadratic_affine_range <;> assumption) | (intros; apply _root_.quadratic_affine_range <;> assumption)) := rfl
#print axioms recovered_0
abbrev quadratic_affine_range
    (A : Matrix (Fin n) (Fin n) ℝ) (b : E) : Set E :=
  {y | y - b ∈ LinearMap.range A.toEuclideanLin}

                                                                                             
                       

@[simp] theorem recovered_1
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : E) :
    y ∈ quadratic_affine_range A b ↔ y - b ∈ LinearMap.range A.toEuclideanLin := by
  first
  | exact _root_.mem_quadratic_affine_range_iff
  | exact _root_.mem_quadratic_affine_range_iff (A := A) (b := b) (y := y)
  | solve | apply _root_.mem_quadratic_affine_range_iff <;> assumption
  | solve | symm; apply _root_.mem_quadratic_affine_range_iff <;> assumption

#print axioms recovered_1
alias «mem_quadratic_affine_range_iff» := recovered_1

private lemma recovered_2 (y x : E) :
    inner ℝ y x = dotProduct y x := by
                                                                                 
  simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct y x)
#print axioms recovered_2
alias «inner_eq_dotProduct» := recovered_2

lemma recovered_3 (φ : E → ℝ) (x : E) :
    sSup (Set.range fun z : E ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x := by
  first
  | exact _root_.erealSsupCoeRangeEq_iff_isMaxOn
  | exact _root_.erealSsupCoeRangeEq_iff_isMaxOn (φ := φ) (x := x)
  | solve | apply _root_.erealSsupCoeRangeEq_iff_isMaxOn <;> assumption
  | solve | symm; apply _root_.erealSsupCoeRangeEq_iff_isMaxOn <;> assumption

#print axioms recovered_3
alias «erealSsupCoeRangeEq_iff_isMaxOn» := recovered_3

lemma recovered_4
    (A : Matrix (Fin n) (Fin n) ℝ) (b y v : E) (c α : ℝ) (hv : A *ᵥ v = 0) :
    dotProduct y (α • v) - quadratic_affine_function A b c (α • v) =
      α * dotProduct (y - b) v - c := by
  first
  | exact _root_.quadraticAffineObjective_on_kernel_ray
  | exact _root_.quadraticAffineObjective_on_kernel_ray (A := A) (b := b) (y := y) (v := v) (c := c) (α := α) (hv := hv)
  | solve | apply _root_.quadraticAffineObjective_on_kernel_ray <;> assumption
  | solve | symm; apply _root_.quadraticAffineObjective_on_kernel_ray <;> assumption

#print axioms recovered_4
alias «quadraticAffineObjective_on_kernel_ray» := recovered_4

theorem recovered_5
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (y : E)
    (hy : y ∈ LinearMap.range A.toEuclideanLin) :
    ∃! x : E, x ∈ LinearMap.range A.toEuclideanLin ∧ A *ᵥ x = y := by
  first
  | exact _root_.quadratic_positive_semidefinite_range_preimage_existsUnique
  | exact _root_.quadratic_positive_semidefinite_range_preimage_existsUnique (A := A) (hA := hA) (y := y) (hy := hy)
  | solve | apply _root_.quadratic_positive_semidefinite_range_preimage_existsUnique <;> assumption
  | solve | symm; apply _root_.quadratic_positive_semidefinite_range_preimage_existsUnique <;> assumption

#print axioms recovered_5
alias «quadratic_positive_semidefinite_range_preimage_existsUnique» := recovered_5

theorem recovered_6
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y x : E) (c : ℝ)
    (hx : x ∈ LinearMap.range A.toEuclideanLin) (hAx : A *ᵥ x = y - b) :
    ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y =
      (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal) := by
  have _hx : x ∈ LinearMap.range A.toEuclideanLin := hx
  let ψ : E → ℝ :=
    fun z ↦ (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c
  let φ : E → ℝ :=
    fun z ↦ inner ℝ y z - quadratic_affine_function A b c z
  have hmaxPsi : IsMaxOn ψ Set.univ x := by
    rw [isMaxOn_univ_iff]
    intro z
    have hnonneg : 0 ≤ dotProduct (z - x) (A *ᵥ (z - x)) := by
      simpa using hA.dotProduct_mulVec_nonneg (z - x)
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) * dotProduct (z - x) (A *ᵥ (z - x)) := by
      nlinarith
    have hsquare :=
      rewrittenQuadraticObjective_completeSquare A b y c x z hA.isHermitian hAx
                                                                                      
    have hlePsi : ψ z ≤ ψ x := by
      have hrewrite :
          ψ z = ψ x - (1 / 2 : ℝ) * dotProduct (z - x) (A *ᵥ (z - x)) := by
        simpa [ψ] using hsquare
      calc
        ψ z = ψ x - (1 / 2 : ℝ) * dotProduct (z - x) (A *ᵥ (z - x)) := hrewrite
        _ ≤ ψ x := by
          nlinarith
    exact hlePsi
  have hmax : IsMaxOn φ Set.univ x := by
    rw [isMaxOn_univ_iff] at hmaxPsi ⊢
    intro z
    have hφz : φ z = ψ z := by
      dsimp [φ, ψ]
      rw [inner_eq_dotProduct y z, quadraticAffineObjective_rewrite]
    have hφx : φ x = ψ x := by
      dsimp [φ, ψ]
      rw [inner_eq_dotProduct y x, quadraticAffineObjective_rewrite]
    rw [hφz, hφx]
    exact hmaxPsi z
  have hsup :
      sSup (Set.range fun z : E ↦
        (((inner ℝ y z : ℝ) : EReal) -
          (quadratic_affine_function A b c z : EReal))) =
        (φ x : EReal) := by
                                                                                    
    simpa [φ, EReal.coe_sub] using
      (erealSsupCoeRangeEq_iff_isMaxOn φ x).2 hmax
  have hvalue : φ x =
        (1 / 2 : ℝ) * dotProduct (y - b) x - c := by
    have hsub : b.ofLp - y.ofLp = -((y - b).ofLp) := by
      ext i
      simp
                                                                                 
    dsimp [φ]
    rw [inner_eq_dotProduct y x, quadraticAffineObjective_rewrite, hAx, hsub,
      neg_dotProduct, dotProduct_comm x (y - b)]
    have hd : (y.ofLp - b.ofLp) ⬝ᵥ x.ofLp = (y - b).ofLp ⬝ᵥ x.ofLp := rfl
    rw [hd]
    ring_nf
                                                                                               
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  calc
    sSup (Set.range fun z : E ↦
        (((inner ℝ y z : ℝ) : EReal) -
          (quadratic_affine_function A b c z : EReal))) =
        (φ x : EReal) :=
      hsup
    _ = (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ (t : EReal)) hvalue
#print axioms recovered_6
alias «convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range» := recovered_6

theorem recovered_7
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y : E) (c : ℝ)
    (hy : y ∉ quadratic_affine_range A b) :
    ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y = ⊤ := by
  have hsymm : A.toEuclideanLin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff).2 hA.isHermitian
  have hyRange : y - b ∉ LinearMap.range A.toEuclideanLin := by
    simpa [mem_quadratic_affine_range_iff] using hy
  obtain ⟨u, huRange, z, hzOrth, hydecomp⟩ :=
    (LinearMap.range A.toEuclideanLin).exists_add_mem_mem_orthogonal (y - b)
  have hzKer : z ∈ LinearMap.ker A.toEuclideanLin := by
    simpa [hsymm.orthogonal_range] using hzOrth
  have hAz : A *ᵥ z.ofLp = 0 := by
    simpa using congrArg WithLp.ofLp (LinearMap.mem_ker.mp hzKer)
  have hzNe : z ≠ 0 := by
    intro hzZero
    apply hyRange
    have hyEq : y - b = u := by
      simpa [hzZero] using hydecomp
    exact hyEq ▸ huRange
  have huz : dotProduct u z = 0 := by
    have huzInner : inner ℝ u z = 0 :=
      Submodule.inner_right_of_mem_orthogonal huRange hzOrth
    rw [inner_eq_dotProduct] at huzInner
    exact huzInner
  have hyz : dotProduct (y - b) z = dotProduct z z := by
                                                                                            
    calc
      dotProduct (y - b) z = dotProduct (u + z) z := by rw [hydecomp]
      _ = dotProduct u z + dotProduct z z := by
        simp [add_dotProduct]
      _ = dotProduct z z := by rw [huz, zero_add]
  have hp : 0 < dotProduct (y - b) z := by
    have hzNonneg : 0 ≤ dotProduct z z := by
      simpa using (dotProduct_self_star_nonneg (z.ofLp : Fin n → ℝ))
    have hzNeZero : dotProduct z z ≠ 0 := by
      intro hzZero
      apply hzNe
      ext i
      simpa using congrArg (fun v : Fin n → ℝ ↦ v i) (dotProduct_self_eq_zero.mp hzZero)
    have hzPos : 0 < dotProduct z z := lt_of_le_of_ne hzNonneg hzNeZero.symm
    rwa [hyz]
  rw [conjugate_function_primal_apply, conjugate_function_apply, EReal.eq_top_iff_forall_lt]
  intro r
  let α : ℝ := (r + c + 1) / dotProduct (y - b) z
  have hα :
      α * dotProduct (y - b) z = r + c + 1 := by
    have hd : dotProduct (y - b) z ≠ 0 := hp.ne'
    calc
      α * dotProduct (y - b) z =
          ((r + c + 1) / dotProduct (y - b) z) * dotProduct (y - b) z := by
        rfl
      _ = r + c + 1 := by
        field_simp [hd]
  have hlt : r < α * dotProduct (y - b) z - c := by
    rw [hα]
    linarith
  have hobj :
      dotProduct y (α • z) - quadratic_affine_function A b c (α • z) =
        α * dotProduct (y - b) z - c := by
                                                                            
    exact quadraticAffineObjective_on_kernel_ray A b y z c α hAz
  have hltE :
      (r : EReal) <
        (((dotProduct y (α • z) - quadratic_affine_function A b c (α • z) : ℝ) : EReal)) := by
    refine EReal.coe_lt_coe_iff.mpr ?_
    rw [hobj]
    exact hlt
  calc
    (r : EReal) <
        (((dotProduct y (α • z) - quadratic_affine_function A b c (α • z) : ℝ) : EReal)) :=
      hltE
    _ = (((inner ℝ y (α • z) : ℝ) : EReal) -
          (quadratic_affine_function A b c (α • z) : EReal)) := by
      rw [EReal.coe_sub, inner_eq_dotProduct y (α • z)]
      simp
    _ ≤ sSup (Set.range fun x : E ↦
        (((inner ℝ y x : ℝ) : EReal) -
          (quadratic_affine_function A b c x : EReal))) := by
      exact le_sSup ⟨α • z, rfl⟩
#print axioms recovered_7
alias «convex_quadratic_function_conjugate_eq_top_of_not_mem_quadratic_affine_range» := recovered_7

theorem recovered_8
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (b y : E) (c : ℝ) :
    (y ∈ quadratic_affine_range A b →
      ∃ x : E,
        x ∈ LinearMap.range A.toEuclideanLin ∧
          A *ᵥ x = y - b ∧
          ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y =
            (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal)) ∧
      (y ∉ quadratic_affine_range A b →
        ((fun z : E ↦ (quadratic_affine_function A b c z : EReal))∗) y = ⊤) := by
  constructor
  · intro hy
    have hyRange : y - b ∈ LinearMap.range A.toEuclideanLin := by
      simpa [mem_quadratic_affine_range_iff] using hy
    rcases
        quadratic_positive_semidefinite_range_preimage_existsUnique A hA (y - b) hyRange with
      ⟨x, hx, _⟩
    refine ⟨x, hx.1, hx.2, ?_⟩
                                                                          
    exact
      convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range
        A hA b y x c hx.1 hx.2
  · intro hy
                                                                                       
    exact
      convex_quadratic_function_conjugate_eq_top_of_not_mem_quadratic_affine_range
        A hA b y c hy
#print axioms recovered_8
alias «convex_quadratic_function_conjugate_eq» := recovered_8
end


end


end Recovery_F_ec0827079e73e92366726d35
