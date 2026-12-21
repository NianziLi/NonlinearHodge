import NonlinearBKNMorphism.Geometry.Correspondence.CoordinatePair

/-!
# Reading harmonicity from brackets of real lifts

The sum of the two lifts of the total connection is the real lift.
Polarization recovers all four curvature components from its bracket.
The three remaining brackets are the components of the pseudo-curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.CoordinatePair

open Coupling LocalField TopologicalSpace CoefficientData

universe u v
variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens (B × F)} {ι : Type v}
    (d : CoordinatePair U ι)

attribute [local instance 100] LieRing.ofAssociativeRing
local instance operatorTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

def totalReal (a : B) : fields U ι := d.T true a + d.T false a

def shifted (a : B) : ι → functions U :=
  d.Γ a + Complex.I • (-(d.R (Complex.I • a) + d.R (Complex.I • a)))

theorem projectable_total (a : B) :
    d.totalReal a = projectable a 0 (d.shifted a) := by
  have hs : d.totalReal a = d.A a + d.D a + (d.φ a + d.ψ a) := by
    change d.A a + d.φ a + (d.D a + d.ψ a) = _
    abel
  have he : d.A a + d.D a = projectable a 0 (d.Γ a) :=
    sum_parts (LocalField.horizontal d.Γ) a
  rw [hs,he,d.sum_fields,← map_add,← map_neg,← map_smul]
  change projectable _ _ _ + projectable 0 0 _ = _
  rw [projectable_add,add_zero,add_zero]
  rfl

private theorem split_total (a : B) (p : Bool) :
    d.T p a = (2 : ℂ)⁻¹ • (d.totalReal a +
      (if p then -Complex.I else Complex.I) • d.totalReal (Complex.I • a)) := by
  have hu : d.T true (Complex.I • a) = Complex.I • d.T true a := by
    change d.A (Complex.I • a) + d.φ (Complex.I • a) = Complex.I • (d.A a + d.φ a)
    rw [map_smul,map_smul,smul_add]
  have hv : d.T false (Complex.I • a) = -Complex.I • d.T false a := by
    change d.D (Complex.I • a) + d.ψ (Complex.I • a) = -Complex.I • (d.D a + d.ψ a)
    rw [map_smulₛₗ,map_smulₛₗ,Complex.conj_I,smul_add]
  rw [totalReal,totalReal,hu,hv]
  cases p <;> simp only [Bool.false_eq_true,↓reduceIte,smul_add,neg_smul,smul_neg,
    smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_neg] <;> module

theorem polarize_total (h : ∀ a b, ⁅d.totalReal a,d.totalReal b⁆ = 0)
    (p q : Bool) (a b : B) : ⁅d.T p a,d.T q b⁆ = 0 := by
  rw [d.split_total,d.split_total]
  simp only [smul_lie,lie_smul,add_lie,lie_add,h,smul_zero,add_zero]

theorem harmonic_of_brackets [FiniteDimensional ℂ B]
    (hf : ∀ a b, ⁅d.totalReal a,d.totalReal b⁆ = 0)
    (hd : ∀ a b, ⁅d.D a,d.D b⁆ = 0)
    (hm : ∀ a b, ⁅d.D a,d.φ b⁆ = 0)
    (hc : ∀ a b, ⁅d.φ a,d.φ b⁆ = 0) : d.Harmonic := by
  intro i t ht a b
  nontriviality F
  let c := atlas i ht
  have h₁ (p q : Bool) :
      Linearization.chartCurvature p q (fun t => (d.coefficients i).total p t a)
        (fun t => (d.coefficients i).total q t b) t a b = 0 := by
    rw [← d.total i ht p a i,← d.total i ht q b i,← FieldChart.coeff_curvature _
      (d.lift i ht p a i) (d.lift i ht q b i) t ht,d.polarize_total hf]
    simp [FieldChart.coeff]
  have e (u : B) : (c.patch i).Lift false u (d.D u) :=
    c.lift01 (symbol_minus d.Γ i ht u) i
  have v (u : B) : (c.patch i).Vertical (d.φ u) := vertical i ht (linearPart d.R u) i
  refine Prod.ext (funext fun p => funext fun q => h₁ p q) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change Linearization.chartCurvature false false (fun t => (d.coefficients i).dbar t a)
        (fun t => (d.coefficients i).dbar t b) t a b = 0
    rw [← d.dbar i ht a i,← d.dbar i ht b i,← FieldChart.coeff_curvature _
      (e a) (e b) t ht,hd]
    simp [FieldChart.coeff]
  · change Linearization.mixedPseudo (fun t => (d.coefficients i).dbar t b)
        (fun t => (d.coefficients i).theta t a) t b = 0
    rw [← d.dbar i ht b i,← d.theta i ht a i,← FieldChart.coeff_pseudo _
      (v a) (e b) t ht,← lie_skew,hm,neg_zero]
    simp [FieldChart.coeff]
  · have hz : (c.patch i).coeff ⁅d.φ a,d.φ b⁆ t = 0 := by rw [hc]; simp [FieldChart.coeff]
    rw [FieldChart.coeff_lie, v a _ _ ht, v b _ _ ht,FieldChart.verticalTerm,
      FieldChart.verticalTerm] at hz
    change fderiv ℂ (fun z => (c.patch i).coeff (d.φ b) (t.1,z)) t.2 ((c.patch i).coeff (d.φ a) t) -
      fderiv ℂ (fun z => (c.patch i).coeff (d.φ a) (t.1,z)) t.2 ((c.patch i).coeff (d.φ b) t) = 0 at hz
    unfold c at hz
    rw [d.theta,d.theta] at hz
    exact hz

end NonlinearBKNMorphism.Graphs.Hamiltonian.CoordinatePair
