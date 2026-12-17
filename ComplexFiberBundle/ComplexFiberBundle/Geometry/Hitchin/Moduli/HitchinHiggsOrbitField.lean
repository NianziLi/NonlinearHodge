import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbitTangent
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSignReconstruction
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Reflection of the descended Higgs field -/

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

open SemisimpleEnergy

variable {G H K U B : Type*} [Group G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  {solution : H × K → Prop} [MulAction G (Subtype solution)] {n : WithTop ℕ∞}

local notation "Orbit" => MulAction.orbitRel.Quotient G (Subtype solution)
local notation "π" => orbitMk (G := G) (X := Subtype solution)

/-- The polynomial configuration representative of the nonabelian
Kodaira–Spencer field reverses sign on the regular quotient. The
representative may be adjusted by an infinitesimal gauge velocity. -/
theorem SolutionInvolution.configurationField_reflection_onOrbit
    {σ : G ≃* G} (R : SolutionInvolution (E := H × K) n solution σ)
    (charts : Orbit → ManifoldOrbitChart (E := H × K) n G solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (act : G → (H × K) → H × K)
    (acts : ∀ g (x : Subtype solution), (g • x).val = act g x)
    (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) n (act g) x)
    (hn : 1 ≤ n) (standard : R.reflect = configurationHiggsReflection)
    (κ : B → K →L[ℂ] H) (θ : Orbit → B → U)
    (represented : ∀ (x : Subtype solution) (b : B),
      Nonempty (OrbitTangentRepresentative (G := G) x (configurationField (κ b) x.val)))
    (descends : ∀ (x : Subtype solution) (b : B), orbitDifferentialAt charts cover act acts hol hn x
      (configurationField (κ b) x.val) = θ (π x) b) :
    letI := manifoldOrbitChartedSpace charts cover
    ∀ q b, mfderiv 𝓘(ℂ,U) 𝓘(ℂ,U) R.onOrbit q (θ q b) = -(θ (R.onOrbit q) b) := by
  apply R.orbitField_reflection_of_representatives charts cover act acts hol hn
    (fun x b => configurationField (κ b) x.val) θ _ represented descends
  intro x b
  change mfderiv 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) R.reflect x.val
      (configurationField (κ b) x.val) = -(configurationField (κ b) (R.reflect x.val))
  rw [standard,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  exact configurationField_higgs_reflection (κ b) x.val

section LinearHiggsField

variable [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The configuration representative depends continuously and
complex linearly on both the configuration and the base tangent. -/
def configurationHiggsLinear (κ : B →L[ℂ] (K →L[ℂ] H)) : H × K →L[ℂ] B →L[ℂ] H × K :=
  (((ContinuousLinearMap.compL ℂ K H (H × K) (ContinuousLinearMap.inl ℂ H K)).comp κ).flip).comp
    (ContinuousLinearMap.snd ℂ H K)

@[simp] theorem configurationHiggsLinear_apply (κ : B →L[ℂ] (K →L[ℂ] H)) (z : H × K) (b : B) :
    configurationHiggsLinear κ z b = configurationField (κ b) z := rfl

/-- For the field constructed by quotienting the configuration
formula, the reflection identity follows without prescribing a
separate field on the quotient. -/
theorem SolutionInvolution.descendedConfigurationHiggs_reflection
    {σ : G ≃* G} (R : SolutionInvolution (E := H × K) n solution σ)
    (charts : Orbit → ManifoldOrbitChart (E := H × K) n G solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (act : G → (H × K) → H × K)
    (acts : ∀ g (x : Subtype solution), (g • x).val = act g x)
    (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) n (act g) x)
    (hn : 1 ≤ n) (standard : R.reflect = configurationHiggsReflection)
    (κ : B →L[ℂ] (K →L[ℂ] H))
    (represented : ∀ (x : Subtype solution) (b : B),
      Nonempty (OrbitTangentRepresentative (G := G) x (configurationHiggsLinear κ x.val b)))
    (gauge : ∀ (g : G) (x : Subtype solution) (b : B), ∃ c : SolutionCurveAt (E := H × K) (g • x),
      (π ∘ c.curve =ᶠ[𝓝 (0 : ℂ)] fun _ => π (g • x)) ∧
      configurationHiggsLinear κ (g • x).val b =
        (show H × K from mfderiv 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) (act g) x.val
          (configurationHiggsLinear κ x.val b)) + c.velocity) :
    letI := manifoldOrbitChartedSpace charts cover
    let θ := descendedOrbitLinearField charts cover act acts hol hn
      (fun x => configurationHiggsLinear κ x.val) represented gauge
    ∀ q b, mfderiv 𝓘(ℂ,U) 𝓘(ℂ,U) R.onOrbit q (θ q b) = -(θ (R.onOrbit q) b) := by
  letI := manifoldOrbitChartedSpace charts cover
  let θ := descendedOrbitLinearField charts cover act acts hol hn
    (fun x => configurationHiggsLinear κ x.val) represented gauge
  apply R.configurationField_reflection_onOrbit charts cover act acts hol hn standard κ
    (fun q b => θ q b) represented
  intro x b
  exact (descendedOrbitLinearField_mk charts cover act acts hol hn
    (fun x => configurationHiggsLinear κ x.val) represented gauge x b).symm

/-- In a regular quotient chart the Higgs coefficient is holomorphic
on a holomorphic base tangent. The formula uses the derivative of
the ambient label and the holomorphic solution lift. -/
theorem configurationHiggs_holomorphic_in_chart
    (charts : Orbit → ManifoldOrbitChart (E := H × K) n G solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (act : G → (H × K) → H × K)
    (acts : ∀ g (x : Subtype solution), (g • x).val = act g x)
    (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) n (act g) x)
    (hn : 1 ≤ n) (h₂ : 2 ≤ n)
    (κ : B →L[ℂ] (K →L[ℂ] H)) (θ : Orbit → B →L[ℂ] U)
    (represented : ∀ (x : Subtype solution) (b : B),
      Nonempty (OrbitTangentRepresentative (G := G) x (configurationHiggsLinear κ x.val b)))
    (descends : ∀ (x : Subtype solution) (b : B),
      orbitDifferentialAt charts cover act acts hol hn x (configurationHiggsLinear κ x.val b) = θ (π x) b)
    (C : ManifoldOrbitChart (E := H × K) n G solution U) (hC : ∃ q, C = charts q)
    {u : U} (hu : u ∈ C.chart.target) (μ : U → B) (hμ : DifferentiableAt ℂ μ u) :
    letI := manifoldOrbitChartedSpace charts cover
    DifferentiableAt ℂ (fun w => (show U from mfderiv 𝓘(ℂ,U) 𝓘(ℂ,U)
      C.chart (C.chart.symm w) (θ (C.chart.symm w) (μ w)))) u := by
  letI := manifoldOrbitChartedSpace charts cover
  let z : U → H × K := Subtype.val ∘ C.lift
  have lift_diff : DifferentiableAt ℂ z u := (C.lift_smooth u hu).contDiffAt.differentiableAt (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have label_diff : DifferentiableAt ℂ (fderiv ℂ C.label) (z u) :=
    ((C.label_smooth u hu).contDiffAt.fderiv_right (m := 1) (by simpa using! h₂)).differentiableAt (by norm_num)
  let T : U → K →L[ℂ] H := κ ∘ μ
  have hT : DifferentiableAt ℂ T u := κ.differentiableAt.comp u hμ
  let f : U → H × K := fun w => configurationHiggsLinear κ (z w) (μ w)
  have hf : DifferentiableAt ℂ f u := by
    have hk : DifferentiableAt ℂ (Prod.snd ∘ z) u :=
      differentiable_snd.differentiableAt.comp u lift_diff
    exact (hT.clm_apply hk).prodMk (differentiableAt_const (0 : K))
  have h := (label_diff.comp u lift_diff).clm_apply hf
  apply h.congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds hu] with w hw
  obtain ⟨a⟩ := represented (C.lift w) (μ w)
  have eq := OrbitTangentRepresentative.chart_projection charts cover act acts hol hn C hw a hC
  rw [descends,C.represents w hw,mfderiv_eq_fderiv] at eq
  exact eq

/-- The coordinate calculation yields a holomorphic section of the
actual tangent bundle of the regular orbit space. The input base
tangent is expressed in a holomorphic trivialization. -/
theorem configurationHiggs_tangentSection_mdifferentiableAt
    (charts : Orbit → ManifoldOrbitChart (E := H × K) n G solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (act : G → (H × K) → H × K)
    (acts : ∀ g (x : Subtype solution), (g • x).val = act g x)
    (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) n (act g) x)
    (hn : 1 ≤ n) (h₂ : 2 ≤ n)
    (κ : B →L[ℂ] (K →L[ℂ] H)) (θ : Orbit → B →L[ℂ] U)
    (represented : ∀ (x : Subtype solution) (b : B),
      Nonempty (OrbitTangentRepresentative (G := G) x (configurationHiggsLinear κ x.val b)))
    (descends : ∀ (x : Subtype solution) (b : B),
      orbitDifferentialAt charts cover act acts hol hn x (configurationHiggsLinear κ x.val b) = θ (π x) b)
    (μ : Orbit → B) (q : Orbit) :
    letI := manifoldOrbitChartedSpace charts cover
    letI : IsManifold 𝓘(ℂ,U) n Orbit := manifoldOrbit_isManifold act acts hol charts cover
    letI : IsManifold 𝓘(ℂ,U) 1 Orbit := IsManifold.of_le hn
    MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,B) μ q →
    MDifferentiableAt 𝓘(ℂ,U) (𝓘(ℂ,U)).tangent
      (fun x => (⟨x,θ x (μ x)⟩ : TangentBundle 𝓘(ℂ,U) Orbit)) q := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold 𝓘(ℂ,U) n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold 𝓘(ℂ,U) 1 Orbit := IsManifold.of_le hn
  intro hμ
  let C := charts q
  have hm : C.chart ∈ atlas U Orbit := Set.mem_range_self q
  have hs : q ∈ C.chart.source := cover q
  let u := C.chart q
  have hu : u ∈ C.chart.target := C.chart.map_source hs
  let μC : U → B := μ ∘ C.chart.symm
  have hμC : DifferentiableAt ℂ μC u := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    have hc : MDifferentiableAt 𝓘(ℂ,U) 𝓘(ℂ,B) μ (C.chart.symm u) := by
      rw [C.chart.left_inv hs]
      exact hμ
    exact hc.comp u (mdifferentiableAt_atlas_symm hm hu)
  let hC : ∃ q', C = charts q' := ⟨q,rfl⟩
  have smooth := configurationHiggs_holomorphic_in_chart charts cover act acts hol hn h₂
    κ θ represented descends C hC hu μC hμC
  have hcoord := (mdifferentiableAt_iff_differentiableAt.mpr smooth).comp q (mdifferentiableAt_atlas hm hs)
  rw [← mdifferentiableWithinAt_univ,mdifferentiableWithinAt_totalSpace]
  refine ⟨mdifferentiableWithinAt_id,?_⟩
  rw [mdifferentiableWithinAt_univ]
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [C.chart.open_source.mem_nhds hs] with x hx
  have label : (mfderiv 𝓘(ℂ,U) 𝓘(ℂ,U) C.chart x : U →L[ℂ] U) =
      tangentCoordChange 𝓘(ℂ,U) x q x := by
    rw [(mdifferentiableAt_atlas hm hx).mfderiv,tangentCoordChange_def]
    simp only [writtenInExtChartAt,mfld_simps]
    rfl
  change tangentCoordChange 𝓘(ℂ,U) x q x (θ x (μ x)) =
    mfderiv 𝓘(ℂ,U) 𝓘(ℂ,U) C.chart (C.chart.symm (C.chart x))
      (θ (C.chart.symm (C.chart x)) (μC (C.chart x)))
  rw [show μC (C.chart x) = μ x from congrArg μ (C.chart.left_inv hx),C.chart.left_inv hx,label]
  rfl

end LinearHiggsField

end NonlinearHodge.PaperGeometry.HitchinSlice
