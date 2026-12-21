import NonlinearBKNMorphism.Geometry.Correspondence.FieldPresentation

/-!
# Comparison with arbitrary representatives of the geometric fields

We use the given chart coefficients only in the open patches. The
curvature tests are independent of how these coefficients are extended
elsewhere.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

variable {ι : Type*}

section Families
variable {D : Type v} [AddCommGroup D] [Module ℝ D]
    (A : D →ₗ[ℝ] ι → B × F → F) (hA : ∀ d i, Regular U (A d i))

/-- Passing from actual local representatives to the common space of
tests preserves linearity. -/
def family (hA : ∀ d i, Regular U (A d i)) : D →ₗ[ℝ] (ι → functions U) where
  toFun d i := restrict (hA d i)
  map_add' d e := by
    funext i
    apply functions_ext
    intro t ht
    rw [Pi.add_apply,Submodule.coe_add,Pi.add_apply,restrict_val _ ht,restrict_val _ ht,
      restrict_val _ ht,map_add]
    rfl
  map_smul' r d := by
    funext i
    apply functions_ext
    intro t ht
    rw [RingHom.id_apply,Pi.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      restrict_val _ ht,restrict_val _ ht,map_smul]
    rfl

theorem family_value (d : D) (i : ι) (ht : x ∈ U) :
    (family A hA d i).val x = A d i x := restrict_val (hA d i) ht

theorem family_germ (d : D) (i : ι) (ht : x ∈ U) :
    (family A hA d i).val =ᶠ[𝓝 x] A d i :=
  (U.isOpen.eventually_mem ht).mono fun _ ht' => family_value A hA d i ht'

theorem family_injective
    (sep : ∀ d, (∀ i t, t ∈ U → A d i t = 0) → d = 0) :
    Function.Injective (family A hA) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  apply sep
  intro i t ht
  rw [← family_value A hA d i ht,hd]
  rfl

theorem family_bracket (d e : D) (a b : B) (i : ι) (ht : x ∈ U) :
    (bracket a b (family A hA d) (family A hA e) i).val x =
      fderiv ℝ (A e i) x (a,A d i x) - fderiv ℝ (A d i) x (b,A e i x) := by
  rw [bracket_val _ _ _ _ _ ht,(family_germ A hA e i ht).fderiv_eq,
    (family_germ A hA d i ht).fderiv_eq,family_value A hA d i ht,family_value A hA e i ht]

end Families

end NonlinearBKNMorphism.Coupling.LocalField

namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

attribute [local instance 100] LieRing.ofAssociativeRing



namespace CoefficientData

variable (d : CoefficientData g H θ θbar x U ι)

open Linearization NzLean.DifferentialGeometry.Lemma232 Filter
open scoped Topology

omit [FiniteDimensional ℂ B] [Nontrivial F] in
private theorem derivatives {u v : B × F → F} {t : B × F} (h : u =ᶠ[𝓝 t] v) :
    fderiv ℝ (fun b => u (b,t.2)) t.1 = fderiv ℝ (fun b => v (b,t.2)) t.1 ∧
    fderiv ℂ (fun z => u (t.1,z)) t.2 = fderiv ℂ (fun z => v (t.1,z)) t.2 := by
  have h₁ : ContinuousAt (fun b => (b,t.2)) t.1 := continuousAt_id.prodMk_nhds continuousAt_const
  have h₂ : ContinuousAt (fun z => (t.1,z)) t.2 := continuousAt_const.prodMk_nhds continuousAt_id
  exact ⟨(h.comp_tendsto h₁).fderiv_eq,(h.comp_tendsto h₂).fderiv_eq⟩

omit [FiniteDimensional ℂ B] [Nontrivial F] in
private theorem germ_mixed {A D A' D' : B × F → F} {t : B × F} (a b : B)
    (hA : A =ᶠ[𝓝 t] A') (hD : D =ᶠ[𝓝 t] D') :
    chartCurvature true false A D t a b = chartCurvature true false A' D' t a b ∧
    mixedPseudo D A t b = mixedPseudo D' A' t b := by
  simp only [chartCurvature,mixedPseudo,fieldBracket,delta,Prod.mk.eta,
    (derivatives hA).1,(derivatives hA).2,(derivatives hD).1,(derivatives hD).2,
    hA.eq_of_nhds,hD.eq_of_nhds,and_self]

/-- Only germ compatibility with the supplied geometric charts is used.
The given connection and Higgs field can have arbitrary extensions off
their patches. -/
theorem of_charts (C : ι → Products.Coefficients B F)
    (he : ∀ i t, t ∈ U → ∀ a,
      (C i).total true t a = (d.coefficients i).total true t a ∧
      (C i).total false t a = (d.coefficients i).total false t a ∧
      (C i).dbar t a = (d.coefficients i).dbar t a ∧
      (C i).theta t a = (d.coefficients i).theta t a)
    (h : ∀ i t, t ∈ U → ∀ a b, (C i).tensors t.1 t.2 a b = 0) :
    d.presentation.Flat ∧ d.presentation.Higgs := by
  have e (i : ι) (t : B × F) (ht : t ∈ U) (a b : B) :
      chartCurvature true false (fun z => (d.coefficients i).total true z a)
        (fun z => (d.coefficients i).total false z b) t a b = 0 ∧
      mixedPseudo (fun z => (d.coefficients i).dbar z b)
        (fun z => (d.coefficients i).theta z a) t b = 0 := by
    have ha : (fun z => (C i).total true z a) =ᶠ[𝓝 t] fun z => (d.coefficients i).total true z a :=
      (U.isOpen.eventually_mem ht).mono fun z hz => (he i z hz a).1
    have hb : (fun z => (C i).total false z b) =ᶠ[𝓝 t] fun z => (d.coefficients i).total false z b :=
      (U.isOpen.eventually_mem ht).mono fun z hz => (he i z hz b).2.1
    have hc : (fun z => (C i).theta z a) =ᶠ[𝓝 t] fun z => (d.coefficients i).theta z a :=
      (U.isOpen.eventually_mem ht).mono fun z hz => (he i z hz a).2.2.2
    have hd : (fun z => (C i).dbar z b) =ᶠ[𝓝 t] fun z => (d.coefficients i).dbar z b :=
      (U.isOpen.eventually_mem ht).mono fun z hz => (he i z hz b).2.2.1
    rw [← (germ_mixed a b ha hb).1,← (germ_mixed a b hc hd).2]
    exact ⟨congrArg (fun p : (Bool → Bool → F) × F × F × F => p.1 true false) (h i t ht a b),
      congrArg (fun p : (Bool → Bool → F) × F × F × F => p.2.2.1) (h i t ht a b)⟩
  constructor
  · intro a b i t ht
    rw [d.coeff_A,d.coeff_D,d.coeff_phi,d.coeff_psi]
    exact (e i t ht a b).1
  · intro a b i t ht
    rw [d.coeff_D,d.coeff_phi]
    exact (e i t ht a b).2


end CoefficientData

end NonlinearBKNMorphism.Graphs.Hamiltonian
