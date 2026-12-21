import NonlinearBKNMorphism.Geometry.HarmonicMetric.MetricPreservation
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConnectionTwo

/-!
# Harmonic linearization using the original relative data

Starting with ordinary adapted charts near the image of the section,
we construct an isometric realization of the actual vertical tangent.
The metric connection preserves the given fiber form and flatness is
tested by brackets on the original bundle. The real-form test uses
only the single family (θ(v) − θ̄(v̄))/2 of holomorphic Killing fields.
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

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian

namespace Chart

variable (C : Chart B E)

/-- The real Killing component of the Higgs field. -/
def realPart (t v : B) : E → E :=
  (2:ℂ)⁻¹ • (fiber (C.T v) t - fiber (C.U v) t)

/-- Membership of the real parts in the Lie algebra of holomorphic
Killing fields, tested only at the zero of the fiber chart. -/
def KillingAt (t : B) : Prop :=
  ∀ v, DifferentiableAt ℂ (C.realPart t v) 0 ∧
    ∀ a b, metricLie (C.g t) (C.realPart t v) 0 a b = 0

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ E] in
theorem real_decomposition (t v : B) :
    fiber (C.T v) t = theta (C.realPart t v) (C.realPart t (-Complex.I • v)) ∧
    fiber (C.U v) t = thetaBar (C.realPart t v) (C.realPart t (-Complex.I • v)) := by
  have hx (w : B) : (2:ℂ) • C.realPart t w = fiber (C.T w) t - fiber (C.U w) t := by
    rw [realPart,smul_inv_smul₀ two_ne_zero]
  have hy : (2:ℂ) • Complex.I • C.realPart t (-Complex.I • v) =
      fiber (C.T v) t + fiber (C.U v) t := by
    rw [smul_comm (2:ℂ) Complex.I,hx,map_smul,map_smulₛₗ,map_neg,Complex.conj_I,neg_neg]
    funext z
    simp [fiber,smul_sub,smul_smul,sub_neg_eq_add]
  constructor
  · apply smul_right_injective (E → E) (two_ne_zero (α := ℂ))
    dsimp only
    rw [theta,smul_add,hx,hy,two_smul]
    abel
  · apply smul_right_injective (E → E) (two_ne_zero (α := ℂ))
    dsimp only
    rw [thetaBar,smul_add,smul_neg,hx,hy,two_smul]
    abel

end Chart

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)
    (A : AlmostConnection P) (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

local notation "O" => Centered.kahlerOperators g A D θ θbar

/-- In a unitary cover, preservation of the Kähler form suffices for the
metric equation. The extension used by Cartan's formula is constructed
by the vertical projection of the original connection. -/
theorem CenteredCover.conditions_of_preserves (F : CenteredCover P u ι)
    (hf : ∀ i, (F.chart i).Unitary g)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hp : PreservesFiberForm g H)
    (hb : SmoothConjugateField P θbar)
    (hk : ∀ i t, t ∈ (F.chart i).base.target → ((F.chart i).data O).KillingAt t) :
    F.Conditions O := by
  refine ⟨fun i => (hf i).data A D θ θbar,?_,hb,?_⟩
  · intro i
    exact (F.chart i).metric_of_preserves H g A D θ θbar (connectionTwo_induces g H)
      ha hd hA hD (connectionTwo_smooth g H) hp
  · intro i t ht v
    let M := (F.chart i).data O
    have h := hk i t ht
    have e := M.real_decomposition t v
    exact ⟨_,_,e.1,e.2,(h v).1,(h _).1,(h v).2,(h _).2⟩

local instance harmonicModelComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- Harmonicity of the pullback along a Higgs-flat section. Both
differential equations are tested on the nonlinear operators. The
output identifies the Hermitian metric and the signed flat pullback
connection on the same smooth vertical bundle. -/
theorem harmonic_section (u : SmoothSection B E P.f)
    (hc : ∀ s, ∃ C : Adapted (B := B) (V := E) P.f P.J, u.map s ∈ C.total.source)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hp : PreservesFiberForm g H)
    (hb : SmoothConjugateField P θbar)
    (hk : ∀ C : Centered P u, C.Unitary g → ∀ t ∈ C.base.target, (C.data O).KillingAt t)
    (hG : ∀ C : Centered P u, C.Unitary g → ∀ s ∈ C.base.source,
      HiggsAt (C.horizontal O false) (C.data O).T (C.base s))
    {K : RealConnection B E P.f} (hK : IsTotalConnection P A D θ θbar K)
    (flat : Graphs.FlatConnection (P := P) K)
    (hu : IsHiggsSection P u D θ) (hf : IsFlat u K) :
    ∃ (F : CenteredCover P u S) (h : F.Conditions O),
      let M := F.atlas h hA hD
      let R := F.realization h hA hD
      ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.LinearHarmonic ∧
      (∀ s (v w : P.T10 (u.map s)),
        (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
          g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
      ∀ i s, s ∈ (F.chart i).base.source →
        let t := (F.chart i).base s
        let Q := M.data i
        LinearHiggsAt (-lin ((F.chart i).horizontal O false)) (-Q.higgs) t ∧
        (∀ v w a, matrixCurvature (-lin Q.flatLift) v w t a = 0) ∧
        ∀ (v : B) (W : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
          RealChart.pullback ((F.chart i).realCoefficient K)
            ((F.chart i).product.localGraph u) G (fun _ => v) W t =
          fderiv ℝ W t v + (Q.chern v t - Q.higgs v t -
            ContinuousLinearMap.adjoint (Q.higgs v t)) (W t) := by
  obtain ⟨F,hF⟩ := exists_unitary_cover u g hc
  have h := F.conditions_of_preserves g H A D θ θbar hF ha hd hA hD hp hb
    (fun i => hk _ (hF i))
  have hm := F.harmonic_of_flat h hA hD hK hu hf
    (fun i => (F.chart i).flat_curvature_germ K flat)
    (fun i => hG _ (hF i))
  refine ⟨F,h,hm.1,hm.2,F.pullback_metric h hA hD,?_⟩
  intro i s hs
  have hm' := F.adapted h hA hD i _ ((F.chart i).base.map_source hs)
  have hg := (F.chart i).linear_higgs O hs hu
    ((F.chart i).hreg O hs hA hD false) hm'.treg (hG _ (hF i) s hs)
  exact ⟨hg.negate,
    (F.chart i).flat_matrix O hs hK hf hm'.flatLift_regular
      ((F.chart i).flat_curvature_germ K flat s hs),
    (F.chart i).signed_pullback O hs hK hf hu hm'⟩

end NonlinearBKNMorphism.HarmonicMetric
