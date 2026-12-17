import ComplexFiberBundle.Geometry.HodgeVariation.HiggsSemiharmonicConfiguration

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : Y → Subtype (stablePair A j.e H e F)}
    {w : Y → Fiber F A j.e H e} {t : Y}

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]

open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

variable {δ : Type*} {l : CurveAtlas S δ} {ρ : δ → κ} {n : ℕ}

theorem configuration_chain_rule (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))
    (b : Y → C.D.Pts) (hb : DifferentiableAt ℝ (fun y => (b y).val) t)
    (he : ∀ᶠ y in 𝓝 t, C.c (b y) = w y) (h : Y) :
    fderiv ℝ (fun y => fiberHamiltonian pr hc ξ (w y)) t h =
      fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) (b t).val
        (fderiv ℝ (fun y => (b y).val) t h) := by
  have hq := ((fiberHamiltonian_holomorphic pr hc ξ C (b t)).1.restrictScalars ℝ).comp
    t hb.hasFDerivAt
  have hv : (fun y => fiberHamiltonian pr hc ξ (w y)) =ᶠ[𝓝 t]
      (chartPull C (fiberHamiltonian pr hc ξ) ∘ fun y => (b y).val) := by
    filter_upwards [he] with y hy
    rw [Function.comp_apply,chartPull_val,hy]
  exact DFunLike.congr_fun (hq.congr_of_eventuallyEq hv).fderiv h

/-- Calculate the Fréchet derivative directly on configurations with a
fixed smooth bundle. The classes require holomorphic frames separately
at each parameter. Their dependence on the parameter is unrestricted. -/
theorem configuration_identity (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (r : Y → Subtype (stablePair A j.e H e F)) (w : Y → Fiber F A j.e H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    (hd : fieldDiff A (fun y => (r y).val) t) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    (∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧ Nonempty (FramedAtlas A l H (r t).val)) ∧
    (∀ h : Y, ∃! q : quadratic j, FieldMixed j hc r t h q ∧
      ∀ ξ : RealTangent j, fderiv ℝ (fun y => fiberHamiltonian pr hc ξ (w y)) t h =
        (1/2 : ℂ) * functional ξ q) ∧
    ∀ ξ : RealTangent j,
      let Φ := fiberHamiltonian pr hc ξ
      let DΦ := fderiv ℝ (fun y => Φ (w y)) t
      HasFDerivAt (fun y => Φ (w y)) DΦ t ∧
      (∀ (C : GeometricChart (fixed F A j.e H e)) (b : Y → C.D.Pts),
        DifferentiableAt ℝ (fun y => (b y).val) t →
        (∀ᶠ y in 𝓝 t, C.c (b y) = w y) →
        ∀ h, DΦ h = fderiv ℂ (chartPull C Φ) (b t).val
          (fderiv ℝ (fun y => (b y).val) t h)) ∧
      ∀ (l : CurveAtlas S (κ × ℂ)) (R : Refines j l Prod.fst)
        (U : FramedAtlas A l H (r t).val) (n : ℕ)
        (B : Module.Basis (Fin n) ℂ Z) (h : Y),
        let H₀ := U.asPair pr hc (r t).property.1 B
        let J := (U.asPrincipal pr hc B).adjoint
        ∀ (K : CompactReduction J) (m : BeltramiRep l)
          (β : forms J star) (ψ : forms J id) (hm : ∀ i z, m.v i z = 0)
          (hs : Semiharmonic ⟨asField H₀,K⟩ m β ψ),
          RepresentsSpeed H e (fun y => (r y).val) t h U ψ.val →
          omegaB H₀ (thetaClass H₀ (R.tangent ξ)) (verticalRepresentative H₀ K m β ψ hm hs) =
            DΦ h := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  obtain ⟨h₁,h₂⟩ := configuration_hamiltonian (j := j) (w := w) (r := r) pr hc hr hd
  refine ⟨atlas_for_representative (j := j) (w t) (r t) (hr t),h₂,?_⟩
  intro ξ
  refine ⟨(h₁ ξ).hasFDerivAt,configuration_chain_rule (j := j) (w := w) pr hc ξ,?_⟩
  intro l R U n B h H₀ J K m β ψ hm hs he
  exact semiharmonic_configuration (j := j) (r := r) (w := w) pr hc hr hd R U B h
    K m β ψ hm hs he ξ

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
