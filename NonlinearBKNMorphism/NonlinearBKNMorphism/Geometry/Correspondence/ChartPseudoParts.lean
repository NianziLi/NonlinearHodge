import NonlinearBKNMorphism.Geometry.Correspondence.CoordinatePair
import NonlinearBKNMorphism.Geometry.Coupling.ChartCurvature

/-!
# Mixed terms on a chart of a projectable field family

Both axes are free. Splitting the real brackets first keeps track of
the interchange of indices in the conjugate pseudocurvature formula.
-/

noncomputable section
namespace NonlinearBKNMorphism

open Coupling Linearization NzLean.DifferentialGeometry.Lemma232
open Coupling.LocalField TopologicalSpace

universe u v w z
variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens (B × F)} {ι : Type v}

attribute [local instance 100] LieRing.ofAssociativeRing
local instance pseudoTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

theorem Coupling.FieldChart.coeff_prime {L : Type w} {E : Type z}
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E]
    (c : FieldChart B F L E) {u b : L} {v : B}
    (hu : c.Lift true v u) (hb : c.Vertical b) (t : B × F) (ht : t ∈ c.domain) :
    c.coeff ⁅u,b⁆ t = mixedPrime (c.coeff u) (c.coeff b) t v := by
  rw [FieldChart.coeff_lie, hu _ _ ht, hb _ _ ht]
  simp only [FieldChart.verticalTerm, mixedPrime, fieldBracket, FieldChart.coeff, Prod.mk.eta]
  abel

namespace Graphs.Hamiltonian.CoordinatePair

variable (q : CoordinatePair U ι)

def gamma (i : ι) (a : B) := (plusPart q.Γ a i).val
def deltaBar (i : ι) (a : B) := (minusPart q.Γ a i).val
def thetaCoeff (i : ι) (a : B) := (linearPart q.R a i).val
def barCoeff (i : ι) (a : B) := ((-antiPart q.R) a i).val

def Gprime (i : ι) (t : B × F) (a b : B) : F :=
  mixedPrime (q.gamma i a) (q.barCoeff i b) t a

def Gdouble (i : ι) (t : B × F) (a b : B) : F :=
  mixedPseudo (q.deltaBar i b) (q.thetaCoeff i a) t b

/-- The lifted mixed curvature and all four terms use a common chart. -/
theorem mixed_curvature [FiniteDimensional ℂ B] (i : ι) (t : B × F) (ht : t ∈ U) (a b : B) :
    chartCurvature true false (fun y => (q.coefficients i).total true y a)
        (fun y => (q.coefficients i).total false y b) t a b =
      chartCurvature true false (q.gamma i a) (q.deltaBar i b) t a b +
      q.Gprime i t a b + q.Gdouble i t a b +
      fieldBracket (fun z => q.thetaCoeff i a (t.1,z)) (fun z => q.barCoeff i b (t.1,z)) t.2 := by
  have hb (f : functions U) : DifferentiableAt ℝ (fun s => f.val (s,t.2)) t.1 :=
    (f.property.1.diff ht).comp t.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have hf (f : functions U) : DifferentiableAt ℂ (fun z => f.val (t.1,z)) t.2 :=
    f.property.1.holomorphic ht
  exact chart_curvature_decomposition (Γ := q.gamma i a) (Δ := q.deltaBar i b)
    (θ := q.thetaCoeff i a) (β := q.barCoeff i b)
    (hb _) (hb _) (hb _) (hb _) (hf _) (hf _) (hf _) (hf _) a b

def realBracket (a b : B) := bracket a 0 (q.Γ a) (q.R b)

def realMixed (a b : B) := (2 : ℂ)⁻¹ •
  (-q.realBracket a b - q.realBracket (Complex.I • a) (Complex.I • b))

def imagMixed (a b : B) := (2 : ℂ)⁻¹ •
  (q.realBracket a (Complex.I • b) - q.realBracket (Complex.I • a) b)

private theorem split_brackets (a b : B) :
    ⁅q.φ b,q.D a⁆ = includeVertical U ι (q.realMixed a b + Complex.I • q.imagMixed a b) ∧
    ⁅q.A a,q.ψ b⁆ = includeVertical U ι (q.realMixed a b - Complex.I • q.imagMixed a b) := by
  let H := LocalField.horizontal q.Γ
  let Z := includeVertical U ι
  let X := fun v => Z (q.R v)
  have e (v w : B) : ⁅H v,X w⁆ = Z (q.realBracket v w) := bracket_lie v 0 (q.Γ v) (q.R w)
  have e' (v w : B) : ⁅X w,H v⁆ = -Z (q.realBracket v w) := by rw [← lie_skew,e]
  have hs (Y : fields U ι) : (2 : ℝ)⁻¹ • Y = (2 : ℂ)⁻¹ • Y := by
    rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  have hφ : q.φ b = X b - Complex.I • X (Complex.I • b) := by
    change Z (q.R b - Complex.I • q.R (Complex.I • b)) = _
    rw [map_sub,map_smul]
  have hψ : q.ψ b = -(X b + Complex.I • X (Complex.I • b)) := by
    change Z (-(q.R b + Complex.I • q.R (Complex.I • b))) = _
    rw [map_neg,map_add,map_smul]
  constructor
  · rw [hφ]
    change ⁅_,(2 : ℝ)⁻¹ • (H a + Complex.I • H (Complex.I • a))⁆ = Z _
    rw [hs]
    simp only [sub_lie,lie_add,smul_lie,lie_smul,e',realMixed,imagMixed,
      map_add,map_sub,map_neg,map_smul,smul_sub,smul_neg,smul_add,
      smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
    module
  · rw [hψ]
    change ⁅(2 : ℝ)⁻¹ • (H a - Complex.I • H (Complex.I • a)),_⁆ = Z _
    rw [hs,smul_lie,lie_neg,lie_add,sub_lie,sub_lie]
    simp only [smul_lie,lie_smul,e,realMixed,imagMixed,map_sub,map_neg,map_smul,
      smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
    module

/-- Real and imaginary combinations of the same four horizontal brackets. -/
theorem mixed_parts (i : ι) (t : B × F) (ht : t ∈ U) (a b : B) :
    q.Gdouble i t b a = (q.realMixed a b i).val t + Complex.I • (q.imagMixed a b i).val t ∧
    q.Gprime i t a b = (q.realMixed a b i).val t - Complex.I • (q.imagMixed a b i).val t := by
  rcases subsingleton_or_nontrivial F with h|h
  · exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  let c := (atlas i ht).patch i
  have hv (Z : ι → functions U) : c.coeff (includeVertical U ι Z) = (Z i).val :=
    atlas_coeff i ht 0 0 Z i
  have hd : c.Lift false a (q.D a) := (atlas i ht).lift01 (symbol_minus q.Γ i ht a) i
  have ha : c.Lift true a (q.A a) := (atlas i ht).lift10 (symbol_plus q.Γ i ht a) i
  have hφ : c.Vertical (q.φ b) := vertical i ht (linearPart q.R b) i
  have hψ : c.Vertical (q.ψ b) := vertical i ht ((-antiPart q.R) b) i
  have eA : c.coeff (q.A a) = q.gamma i a := by
    rw [A,horizontal_plus]
    exact atlas_coeff i ht _ _ _ i
  have eD : c.coeff (q.D a) = q.deltaBar i a := by
    rw [D,horizontal_minus]
    exact atlas_coeff i ht _ _ _ i
  have eφ : c.coeff (q.φ b) = q.thetaCoeff i b := hv _
  have eψ : c.coeff (q.ψ b) = q.barCoeff i b := hv _
  have h₁ := c.coeff_pseudo hφ hd t ht
  have h₂ := c.coeff_prime ha hψ t ht
  rw [(q.split_brackets a b).1,hv,eD,eφ] at h₁
  rw [(q.split_brackets a b).2,hv,eA,eψ] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

end Graphs.Hamiltonian.CoordinatePair
end NonlinearBKNMorphism
