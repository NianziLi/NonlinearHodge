import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicSectionOperators
import NonlinearBKNMorphism.Geometry.Correspondence.AssociatedDerivative

/-!
# The harmonic bundle on the pullback of the relative tangent bundle

The flat derivative with positive Higgs sign is the metric dual of
the geometric pullback. We identify its Chern and Higgs terms in
the holomorphic frames of the section.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance positiveSectionRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance positiveSectionRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance positiveSectionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {K : RealConnection B E P.f} {u : SmoothSection B E P.f}

open UnitaryRecovery

variable {C : Graphs.BaseCover (Graphs.dolbeaultJ P D)} {hC : C.toCover.Smooth}

/-- The simultaneous section carries a harmonic bundle. Its metric,
Dolbeault operator and Higgs field agree with those on the pullback.
Both flat derivatives and the Chern derivative are global. -/
def HarmonicPullback (g : FiberwiseKahlerMetric P) (A : AlmostConnection P)
    (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (K : RealConnection B E P.f)
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ) : Prop :=
  let O := Centered.kahlerOperators g A D θ θbar
  let H := C.sectionFrames hC hθ u hu
  let Θ := C.sectionHiggs hC hθ u hu
  SectionSimpson g A D θ θbar K C hC hθ u hu ∧
  ∃ (hA : RelativeLift A) (hD : Lifting D) (F : CenteredCover P u X) (h : F.Conditions O),
    let M := F.atlas h hA hD
    let R := F.realization h hA hD
    ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧
    M.LinearHarmonic ∧ M.CovariantLaws ∧
    M.IsConnection (fun i => (M.data i).chern) ∧
    M.IsConnection (fun i => (M.data i).associated) ∧
    (∀ (σ : ∀ x, M.verticalBundle.Fiber x) s v, M.associatedDerivative σ s v + M.covariant σ s v =
      M.chernDerivative σ s v + M.chernDerivative σ s v) ∧
    (∀ (σ τ : ∀ x, M.verticalBundle.Fiber x)
      (s : S) (_hs : M.SectionDiffAt σ s) (_ht : M.SectionDiffAt τ s) (v : B),
      let i := M.indexAt s
      let t := M.baseChart i s
      fderiv ℝ (fun r => inner ℂ (M.coefficients σ i r) (M.coefficients τ i r)) t
        (M.velocity i s v) =
        inner ℂ (show E from M.associatedDerivative σ s v) (show E from τ s) +
          inner ℂ (show E from σ s) (show E from M.covariant τ s v)) ∧
    (∀ s (v w : P.T10 (u.map s)),
      (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
        g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
    ∀ i s (hi : s ∈ (F.chart i).base.source),
      let t := (F.chart i).base s
      let Q := M.data i
      let e := R.frameEquiv (i := i) hi
      (∀ a : P.T10 (u.map s), (M.verticalBundle.localTriv i ⟨s,R.pullbackEquiv s a⟩).2 = e a) ∧
      LinearHiggsAt (matrix01 Q.chern) Q.higgs t ∧
      (∀ v w a, matrixCurvature Q.associated v w t a = 0) ∧
      (∀ v, Q.associated v t = Q.chern v t + Q.higgs v t + ContinuousLinearMap.adjoint (Q.higgs v t)) ∧
      (∀ p, s ∈ H.source p →
        let J := jet ((F.chart i).mixedChange (C.product hC (u.map p)))
        (∀ a, ContDiffAt ℝ ∞ (fun z => J z a) t) ∧
        (∀ a : P.T10 (u.map s), J t (e a) = (H.core.localTriv p ⟨s,H.identify s a⟩).2) ∧
        ∀ v a, dbarEnd J v t a = J t (matrix01 Q.chern v t a)) ∧
      (∀ b (a : H.core.Fiber s),
        e ((H.identify s).symm (Θ s b a)) =
          Q.higgs (M.velocity i s b) t (e ((H.identify s).symm a))) ∧
      ∀ σ : ∀ x, P.T10 (u.map x),
        let W := fun x => R.pullbackEquiv x (σ x)
        M.SectionDiffAt W s → ∀ (v : B) (G : B × E → E →L[ℝ] E →L[ℝ] E),
          e (R.verticalCovariant σ s v) =
            RealChart.pullback ((F.chart i).realCoefficient K) ((F.chart i).product.localGraph u)
              G (fun _ => M.velocity i s v) (M.coefficients W i) t

theorem SectionSimpson.harmonic
    {hθ : (Graphs.realHiggs P θ).Integrable C.toCover} {hu : IsHiggsSection P u D θ}
    (h : SectionSimpson g A D θ θbar K C hC hθ u hu) :
    HarmonicPullback g A D θ θbar K C hC hθ u hu := by
  refine ⟨h,?_⟩
  obtain ⟨_,hA,hD,F,hF,hs,hm,hl,metric,hp⟩ := h
  let M := F.atlas hF hA hD
  have hM := F.smooth hF hA hD
  refine ⟨hA,hD,F,hF,hs,hm,hl,M.chern_laws hM hm hl,M.associated_laws hM hm hl,
    M.chern_midpoint,M.derivative_pairing hm,metric,?_⟩
  intro i s hi
  obtain ⟨he,hg,_,_,hr,hgauge,heq,_,hcov⟩ := hp i s hi
  have ht : (F.chart i).base s ∈ (M.baseChart i).target := (F.chart i).base.map_source hi
  refine ⟨he,?_,(hm.localEquations i _ ht).flat,fun _ => rfl,hgauge,?_,hcov⟩
  · have e := hg.negate
    rw [neg_neg] at e
    exact e
  · intro b a
    have eq := heq b a
    rw [map_neg,map_neg,(hr _).2,neg_apply] at eq
    exact neg_injective eq

end NonlinearBKNMorphism.HarmonicMetric
