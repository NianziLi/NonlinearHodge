import NonlinearBKNMorphism.Geometry.Correspondence.FieldPresentation
import NonlinearBKNMorphism.Geometry.Correspondence.RealCurvature

/-!
# Curvature membership from chart tensors

The coefficients of the horizontal lift and the real Higgs generators
are sufficient to define all the ordinary chart curvature tensors. The
harmonic equations force the real curvature to take values in the same
Lie subspace as the generators.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling LocalField TopologicalSpace CoefficientData

universe u v
variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens (B × F)} {ι : Type v}

attribute [local instance 100] LieRing.ofAssociativeRing
local instance pairTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

structure CoordinatePair (U : Opens (B × F)) (ι : Type v) where
  Γ : B →ₗ[ℝ] (ι → functions U)
  R : B →ₗ[ℝ] (ι → functions U)

namespace CoordinatePair

variable (d : CoordinatePair U ι)

def coefficients [FiniteDimensional ℂ B] (i : ι) : Products.Coefficients B F where
  total p t := if p then
      contract i t ((plusPart d.Γ + linearPart d.R).restrictScalars ℝ)
    else contract i t (antiReal (minusPart d.Γ + (-antiPart d.R)))
  dbar t := contract i t (antiReal (minusPart d.Γ))
  theta t := contract i t ((linearPart d.R).restrictScalars ℝ)

def A := plusPart (LocalField.horizontal d.Γ)
def D := minusPart (LocalField.horizontal d.Γ)
def φ := (includeVertical U ι).comp (linearPart d.R)
def ψ := (includeVertical U ι).comp (-antiPart d.R)
def T (p : Bool) (a : B) : fields U ι := if p then d.A a + d.φ a else d.D a + d.ψ a

variable {k : Submodule ℝ (ι → functions U)}

theorem paired_φ (h : ∀ a, d.R a ∈ k) (a : B) :
    Paired (· ∈ embed k) (d.φ a) (-d.ψ a) := by
  let V := includeVertical U ι
  refine ⟨V (d.R a),-V (d.R (Complex.I • a)),mem_embed.mpr (h _),
    (embed k).neg_mem (mem_embed.mpr (h _)),?_,?_⟩
  · change V (d.R a - Complex.I • d.R (Complex.I • a)) = _
    rw [map_sub,map_smul,smul_neg,sub_eq_add_neg]
  · change -V (-(d.R a + Complex.I • d.R (Complex.I • a))) = _
    rw [map_neg,neg_neg,map_add,map_smul,smul_neg,sub_neg_eq_add]

theorem paired_A (h : ∀ b Z, Z ∈ k → bracket b 0 (d.Γ b) Z ∈ k) (a : B) :
    Paired (Normalizes (embed k)) (d.A a) (d.D a) := by
  let H := LocalField.horizontal d.Γ
  let r := (2 : ℝ)⁻¹
  have hn (b : B) : Normalizes (embed k) (H b) := by
    rintro _ ⟨Z,hZ,rfl⟩
    change ⁅projectable b 0 (d.Γ b),projectable 0 0 Z⁆ ∈ _
    rw [bracket_lie]
    exact mem_embed.mpr (h _ _ hZ)
  have hs (b : B) : Normalizes (embed k) (r • H b) := by
    intro Z hZ
    have he (v : fields U ι) : r • v = (r : ℂ) • v := by
      simp
    rw [he,smul_lie,← he]
    exact (embed k).smul_mem _ (hn b Z hZ)
  refine ⟨r • H a,-(r • H (Complex.I • a)),hs a,?_,?_,?_⟩
  · intro Z hZ
    rw [neg_lie]
    exact (embed k).neg_mem (hs _ _ hZ)
  · change r • (H a - Complex.I • H (Complex.I • a)) = _
    rw [smul_sub,smul_neg,smul_comm Complex.I r,sub_eq_add_neg]
  · change r • (H a + Complex.I • H (Complex.I • a)) = _
    rw [smul_add,smul_neg,smul_comm Complex.I r,sub_neg_eq_add]

theorem sum_fields (a : B) : d.φ a + d.ψ a =
    Complex.I • (-(includeVertical U ι (d.R (Complex.I • a)) +
      includeVertical U ι (d.R (Complex.I • a)))) := by
  let V := includeVertical U ι
  change V (d.R a - Complex.I • d.R (Complex.I • a)) +
      V (-(d.R a + Complex.I • d.R (Complex.I • a))) = Complex.I • (-(V _ + V _))
  rw [map_sub,map_neg,map_add,map_smul,smul_neg,smul_add]
  abel

section Equations

variable [FiniteDimensional ℂ B] [Nontrivial F] {y : B × F} (i₀ : ι) (hy : y ∈ U)
local notation "c" => atlas i₀ hy

omit [FiniteDimensional ℂ B] in
theorem vertical (Z : ι → functions U) (i : ι) :
    ((c).patch i).Vertical (includeVertical U ι Z) := by
  apply (c).vertical
  change symbol (projectable 0 0 Z) = _
  rw [symbol_projectable i₀ hy]
  simp

omit [FiniteDimensional ℂ B] in
theorem lift (p : Bool) (a : B) (i : ι) : ((c).patch i).Lift p a (d.T p a) := by
  cases p
  · exact FieldChart.lift_add _ ((c).lift01 (symbol_minus d.Γ i₀ hy a) i) (vertical i₀ hy _ i)
  · exact FieldChart.lift_add _ ((c).lift10 (symbol_plus d.Γ i₀ hy a) i) (vertical i₀ hy _ i)

theorem total (p : Bool) (a : B) (i : ι) :
    ((c).patch i).coeff (d.T p a) = fun t => (d.coefficients i).total p t a := by
  cases p
  · change ((c).patch i).coeff (minusPart (LocalField.horizontal d.Γ) a +
      projectable 0 0 ((-antiPart d.R) a)) = _
    rw [FieldChart.coeff_add,horizontal_minus,atlas_coeff,atlas_coeff]
    rfl
  · change ((c).patch i).coeff (plusPart (LocalField.horizontal d.Γ) a +
      projectable 0 0 (linearPart d.R a)) = _
    rw [FieldChart.coeff_add,horizontal_plus,atlas_coeff,atlas_coeff]
    rfl

theorem dbar (a : B) (i : ι) :
    ((c).patch i).coeff (d.D a) = fun t => (d.coefficients i).dbar t a := by
  rw [D,horizontal_minus,atlas_coeff]
  rfl

theorem theta (a : B) (i : ι) :
    ((c).patch i).coeff (d.φ a) = fun t => (d.coefficients i).theta t a :=
  atlas_coeff i₀ hy 0 0 (linearPart d.R a) i

def Harmonic : Prop := ∀ i t, t ∈ U → ∀ a b, (d.coefficients i).tensors t.1 t.2 a b = 0

variable (h : d.Harmonic)
include i₀ hy h

theorem total_flat (p q : Bool) (a b : B) : ⁅d.T p a,d.T q b⁆ = 0 := by
  apply (c).separates
  intro i t ht
  rw [FieldChart.coeff_curvature _ (d.lift i₀ hy p a i) (d.lift i₀ hy q b i) t ht,
    d.total,d.total]
  exact congrArg (fun p' : (Bool → Bool → F) × F × F × F => p'.1 p q) (h i t ht a b)

theorem dbar_flat (a b : B) : ⁅d.D a,d.D b⁆ = 0 := by
  apply (c).separates
  intro i t ht
  have e (u : B) : ((c).patch i).Lift false u (d.D u) :=
    (c).lift01 (symbol_minus d.Γ i₀ hy u) i
  rw [FieldChart.coeff_curvature _ (e a) (e b) t ht,d.dbar,d.dbar]
  exact congrArg (fun p' : (Bool → Bool → F) × F × F × F => p'.2.1) (h i t ht a b)

theorem mixed (a b : B) : ⁅d.D a,d.φ b⁆ = 0 := by
  rw [← lie_skew]
  apply neg_eq_zero.mpr
  apply (c).separates
  intro i t ht
  have e : ((c).patch i).Lift false a (d.D a) := (c).lift01 (symbol_minus d.Γ i₀ hy a) i
  have v : ((c).patch i).Vertical (d.φ b) := vertical i₀ hy (linearPart d.R b) i
  rw [FieldChart.coeff_pseudo _ v e t ht,d.dbar,d.theta]
  exact congrArg (fun p' : (Bool → Bool → F) × F × F × F => p'.2.2.1) (h i t ht b a)

theorem commuting (a b : B) : ⁅d.φ a,d.φ b⁆ = 0 := by
  apply (c).separates
  intro i t ht
  have v (e : B) : ((c).patch i).Vertical (d.φ e) := vertical i₀ hy (linearPart d.R e) i
  rw [FieldChart.coeff_lie, v a _ _ ht, v b _ _ ht,FieldChart.verticalTerm,FieldChart.verticalTerm]
  change fderiv ℂ (fun z => ((c).patch i).coeff (d.φ b) (t.1,z)) t.2 (((c).patch i).coeff (d.φ a) t) -
    fderiv ℂ (fun z => ((c).patch i).coeff (d.φ a) (t.1,z)) t.2 (((c).patch i).coeff (d.φ b) t) = _
  rw [d.theta,d.theta]
  exact congrArg (fun p' : (Bool → Bool → F) × F × F × F => p'.2.2.2) (h i t ht a b)

/-- Curvature membership follows from the Lie algebra of the real
generators, horizontal preservation, and all the harmonic tensors. -/
theorem curvature_mem
    (hr : ∀ Z ∈ k, Complex.I • Z ∈ k → Z = 0)
    (hc : ∀ Z ∈ k, ∀ W ∈ k, bracket 0 0 Z W ∈ k)
    (hh : ∀ b Z, Z ∈ k → bracket b 0 (d.Γ b) Z ∈ k)
    (hm : ∀ b, d.R b ∈ k) (a b : B) : bracket a b (d.Γ a) (d.Γ b) ∈ k := by
  have ht : ∀ z ∈ embed k, Complex.I • z ∈ embed k → z = 0 := by
    rintro _ ⟨Z,hZ,rfl⟩ he
    change Complex.I • includeVertical U ι Z ∈ embed k at he
    rw [← map_smul,mem_embed] at he
    change includeVertical U ι Z = _
    rw [hr _ hZ he,map_zero]
  have hc' : ∀ z w, z ∈ embed k → w ∈ embed k → ⁅z,w⁆ ∈ embed k := by
    rintro _ _ ⟨Z,hZ,rfl⟩ ⟨W,hW,rfl⟩
    change ⁅projectable 0 0 Z,projectable 0 0 W⁆ ∈ embed k
    rw [bracket_lie,mem_embed]
    exact hc Z hZ W hW
  have hs (v : B) : d.A v + d.D v + (d.φ v + d.ψ v) = d.T true v + d.T false v := by
    change _ = d.A v + d.φ v + (d.D v + d.ψ v)
    abel
  have he := real_curvature ht hc' (d.paired_A hh) (d.paired_φ hm)
    (d.dbar_flat i₀ hy h) (d.commuting i₀ hy h) (d.mixed i₀ hy h)
    (d.total_flat i₀ hy h false false) (by
      intro u v
      rw [hs,hs,add_lie,lie_add,lie_add (d.T false u)]
      simp only [d.total_flat i₀ hy h,add_zero]) a b
  have eq (v : B) : d.A v + d.D v = projectable v 0 (d.Γ v) :=
    sum_parts (LocalField.horizontal d.Γ) v
  rw [eq,eq,bracket_lie,d.sum_fields,d.sum_fields,smul_lie,lie_smul,smul_smul,
    Complex.I_mul_I,neg_one_smul,neg_neg] at he
  apply mem_embed.mp
  rw [he]
  have hv (u : B) := (embed k).neg_mem ((embed k).add_mem (mem_embed.mpr (hm u)) (mem_embed.mpr (hm u)))
  exact hc' _ _ (hv _) (hv _)

end Equations

end CoordinatePair

end NonlinearBKNMorphism.Graphs.Hamiltonian
