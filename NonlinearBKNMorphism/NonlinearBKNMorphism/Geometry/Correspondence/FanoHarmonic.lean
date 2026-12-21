import NonlinearBKNMorphism.Geometry.Correspondence.FanoDeterminant

/-!
# Fano flat sections for a smooth total space

The adapted Chern form is the scalar multiple of the closed coupling
form determined by the harmonic data. The determinant line itself lives
on the base. Both the degree criterion and signed linearization use the
complex structure of the harmonic connection.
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
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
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

local instance adaptedFanoRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance adaptedFanoRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance adaptedFanoComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (l : ℝ) (hl : 0 < l) (ke : Einstein C hC g l)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Nontrivial F] [FiniteDimensional ℂ F] {U : X → Opens (B × F)} {ι : X → Type*}

open LocalField GeometricData

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

variable (q : HarmonicCharts g H θ θbar U ι)
  (hc : ∀ x, ∀ a ∈ (q.presentation x).k, ∀ b ∈ (q.presentation x).k,
      ⁅a,b⁆ ∈ (q.presentation x).k)

local notation "dimB" => Module.finrank ℂ B

include hl ke ha hd hc in
/-- The Einstein normalization identifies the whole form, including its
horizontal component. -/
theorem chartRicci_coupling (hA : RelativeLift A)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    l⁻¹ • chartRicci C hC g = q.coupling := by
  let curv := l⁻¹ • chartRicci C hC g
  have ind := chartRicci_induces C hC g H A ha hd hA q.preserves hl ke
  have hh : Global.Horizontal B P.f (curv - q.coupling) := horizontal_difference
    (fun x b => ⟨H.lift x b,H.right x b,fun v hv =>
      ⟨q.induces.orthogonal x b ⟨v,hv⟩,ind.orthogonal x b ⟨v,hv⟩⟩⟩)
    (fun x u v hu hv => (q.induces.restricts x ⟨u,hu⟩ ⟨v,hv⟩).trans
      (ind.restricts x ⟨u,hu⟩ ⟨v,hv⟩).symm)
  have hor (x : X) (a b : B) :
      val (curv - q.coupling) x ![H.lift x a,H.lift x b] = 0 := by
    have he := q.corrected x a b
    change q.coupling x ![H.lift x a,H.lift x b] + realPotential q.presentation x ![a,b] = 0 at he
    rw [chart_normalization C hC l hl ke ha hd q hc hA hθ hU] at he
    change l⁻¹ * chartRicci C hC g x ![H.lift x a,H.lift x b] -
      q.coupling x ![H.lift x a,H.lift x b] = 0
    rw [chartRicci_horizontal C hC g H A ha hd hA q.preserves,
      neg_mul, mul_neg, eq_neg_of_add_eq_zero_left he, sub_self]
  apply sub_eq_zero.mp
  funext x
  apply two_ext (A := B × E)
  intro a b
  let u := Global.D (B × E) B P.f x a
  let v := Global.D (B × E) B P.f x b
  have hu : Global.D (B × E) B P.f x a =
      Global.D (B × E) B P.f x (H.lift x u) := (H.right x u).symm
  have hv : Global.D (B × E) B P.f x b =
      Global.D (B × E) B P.f x (H.lift x v) := (H.right x v).symm
  exact (horizontal_congr hh hu hv).trans (hor x u v)

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (dΩ : Subfibrations.ClosedTwo Ω)

/-- Section criterion and signed harmonic linearization on the same tangent bundle. -/
def FanoConclusion (g : FiberwiseKahlerMetric P) (A : AlmostConnection P)
    (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (K₀ : RealConnection B E P.f)
    (R : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hR : R.toCover.Smooth)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω) : Prop :=
  ∀ u : SmoothSection B E P.f,
    (IsFlat u K₀ ↔ ∃ hu : IsHiggsSection P u D θ,
      twoDegree Ω hΩ (adaptedDet R hR g u hu).c₁ = 0) ∧
    (IsFlat u K₀ → ∃ (hA : RelativeLift A) (hD : Lifting D)
        (F : CenteredCover P u X) (h : F.Conditions (Centered.kahlerOperators g A D θ θbar)),
        let M := F.atlas h hA hD
        let R := F.realization h hA hD
        ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.LinearHarmonic ∧
        (∀ s (v w : P.T10 (u.map s)),
          (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
            g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
        ∀ i s, s ∈ (F.chart i).base.source →
          let t := (F.chart i).base s
          let Q := M.data i
          LinearHiggsAt (-lin ((F.chart i).horizontal (Centered.kahlerOperators g A D θ θbar) false)) (-Q.higgs) t ∧
          (∀ v w a, matrixCurvature (-lin Q.flatLift) v w t a = 0) ∧
          ∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
            RealChart.pullback ((F.chart i).realCoefficient K₀)
              ((F.chart i).product.localGraph u) G (fun _ => v) Z t =
            fderiv ℝ Z t v + (Q.chern v t - Q.higgs v t -
              ContinuousLinearMap.adjoint (Q.higgs v t)) (Z t))

local notation "Kq" => totalConnection P H θ θbar q.conjugate

include hl ke ha hd hc dΩ in
theorem fano_adapted_charts (hn : 0 < dimB)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) Kq)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    FanoConclusion g A D θ θbar Kq C hC hΩ := by
  have par := q.action.toFiberAction.localParallel q.conjugate q.law q.parallel q.induces
  have hρ := chartRicci_coupling C hC l hl ke ha hd q hc hA hθ hU
  obtain ⟨fr,hfr,iff⟩ := fano_from_integrable q.induces q.smooth q.conjugate ha hd hΩ dΩ
    q.presentation par q.flat q.higgs q.corrected hn l hl q.closed hA hD flat
    C.toCover hC hθ hU
  have eq : (fun x => l • bilinear (val q.coupling x)) =
      (fun x => bilinear (val (chartRicci C hC g) x)) := by
    rw [← hρ]
    funext x
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact mul_inv_cancel_left₀ hl.ne' _
  intro u
  refine ⟨?_, fun h => ⟨hA,hD,(iff u).2 h⟩⟩
  have h := (iff u).1
  rw [eq] at h
  refine h.trans ⟨fun ⟨hu,he⟩ => ⟨hu,?_⟩,fun ⟨hu,he⟩ => ⟨hu,?_⟩⟩
  · exact (adapted_degree C hC g u hu Ω hΩ hn hfr).symm.trans he
  · exact (adapted_degree C hC g u hu Ω hΩ hn hfr).trans he

variable {m : FiberComoment B E P.f}
  (r : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
  (hp : m.Parallel H) (he : Equivariant g m) (hr : RelativeLaw g m)
  (hs : PreservesFiberForm g H) (ht : ∀ x, (r x).pair.Harmonic)

local notation "K" => totalConnection P H θ θbar
  (HarmonicCharts.conjugate (HarmonicCharts.of_coordinates r hp he hr hs ht))

include hl ke ha hd dΩ in
theorem fano_adapted_axes (hn : 0 < dimB)
    (flat : Graphs.FlatConnection (P := P) K) :
    FanoConclusion g A D θ θbar K C hC hΩ := by
  exact fano_adapted_charts C hC l hl ke ha hd (HarmonicCharts.of_coordinates r hp he hr hs ht)
    (HarmonicCharts.closed_of_coordinates r hp he hr hs ht) hΩ dΩ hn
    (HolomorphicAxes.relativeLift r ha) (HolomorphicAxes.lifting r hd) flat
    (axes_higgs hd r ht C.toCover hC) (HolomorphicAxes.preservesAnti r)

end NonlinearBKNMorphism.HarmonicMetric
