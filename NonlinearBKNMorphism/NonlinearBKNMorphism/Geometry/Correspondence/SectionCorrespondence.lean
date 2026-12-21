import NonlinearBKNMorphism.Geometry.Correspondence.SectionGauge
import NonlinearBKNMorphism.Geometry.Correspondence.SectionRecovery

/-!
# The vector bundle correspondence along a simultaneous section

The two bundles are identified through their actual vertical fibers.
One metric and one system of unitary frames realize the flat operator,
the holomorphic structure and the signed Higgs field. The recovery
formulas use the adjoint of the original flat coefficient.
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

local instance signedSectionRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance signedSectionRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance signedSectionComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {K : RealConnection B E P.f} {u : SmoothSection B E P.f}

open UnitaryRecovery

variable {C : Graphs.BaseCover (Graphs.dolbeaultJ P D)} {hC : C.toCover.Smooth}

/-- The Simpson relation for the pullback of the vertical tangent space.
The flat covariant derivative is read in every unitary frame. Its compact
part has the Dolbeault operator of the holomorphic pullback and its
self-adjoint part recovers the signed field on that very bundle. -/
def SectionSimpson (g : FiberwiseKahlerMetric P) (A : AlmostConnection P)
    (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (K : RealConnection B E P.f)
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ) : Prop :=
  let O := Centered.kahlerOperators g A D θ θbar
  let H := C.sectionFrames hC hθ u hu
  let Θ := C.sectionHiggs hC hθ u hu
  C.SectionHiggsStructure hC hθ u hu ∧
  ∃ (hA : RelativeLift A) (hD : Lifting D) (F : CenteredCover P u X) (h : F.Conditions O),
    let M := F.atlas h hA hD
    let R := F.realization h hA hD
    ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧
    M.LinearHarmonic ∧ M.CovariantLaws ∧
    (∀ s (v w : P.T10 (u.map s)),
      (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
        g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
    ∀ i s (hi : s ∈ (F.chart i).base.source),
      let t := (F.chart i).base s
      let Q := M.data i
      let e := R.frameEquiv (i := i) hi
      let B₀ := M.flatMatrix i
      (∀ a : P.T10 (u.map s), (M.verticalBundle.localTriv i ⟨s,R.pullbackEquiv s a⟩).2 = e a) ∧
      LinearHiggsAt (matrix01 Q.chern) (-Q.higgs) t ∧
      (∀ v w a, matrixCurvature B₀ v w t a = 0) ∧
      (∀ v, B₀ v t = Q.chern v t + (-Q.higgs v t) + ContinuousLinearMap.adjoint (-Q.higgs v t)) ∧
      (∀ v, compactPart B₀ v t = Q.chern v t ∧ field B₀ v t = -Q.higgs v t) ∧
      (∀ p, s ∈ H.source p →
        let J := jet ((F.chart i).mixedChange (C.product hC (u.map p)))
        (∀ a, ContDiffAt ℝ ∞ (fun z => J z a) t) ∧
        (∀ a : P.T10 (u.map s), J t (e a) = (H.core.localTriv p ⟨s,H.identify s a⟩).2) ∧
        ∀ v a, dbarEnd J v t a = J t (matrix01 Q.chern v t a)) ∧
      (∀ b (a : H.core.Fiber s),
        e ((H.identify s).symm (-(Θ s b a))) =
          field B₀ (M.velocity i s b) t (e ((H.identify s).symm a))) ∧
      (∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
        RealChart.pullback ((F.chart i).realCoefficient K) ((F.chart i).product.localGraph u)
          G (fun _ => v) Z t = fderiv ℝ Z t v + B₀ v t (Z t)) ∧
      ∀ σ : ∀ x, P.T10 (u.map x),
        let W := fun x => R.pullbackEquiv x (σ x)
        M.SectionDiffAt W s → ∀ (v : B) (G : B × E → E →L[ℝ] E →L[ℝ] E),
          e (R.verticalCovariant σ s v) =
            RealChart.pullback ((F.chart i).realCoefficient K) ((F.chart i).product.localGraph u)
              G (fun _ => M.velocity i s v) (M.coefficients W i) t

/-- A common centered system realizes the two operators whenever its
positive harmonic equations hold and the signed operator is the actual
flat pullback. This construction uses no global degree assumptions. -/
theorem SectionSimpson.of_centered
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hu : IsHiggsSection P u D θ) (hA : RelativeLift A) (hD : Lifting D)
    (F : CenteredCover P u X) (h : F.Conditions (Centered.kahlerOperators g A D θ θbar))
    (hs : ContMDiffVectorBundle ∞ E (F.atlas h hA hD).realBundle.Fiber IB)
    (hm : (F.atlas h hA hD).LinearHarmonic)
    (hp : ∀ i s, s ∈ (F.chart i).base.source →
      let t := (F.chart i).base s
      let M := F.atlas h hA hD
      (∀ v w a, matrixCurvature (-lin (M.data i).flatLift) v w t a = 0) ∧
      ∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
        RealChart.pullback ((F.chart i).realCoefficient K) ((F.chart i).product.localGraph u)
          G (fun _ => v) Z t = fderiv ℝ Z t v + M.flatMatrix i v t (Z t)) :
    SectionSimpson g A D θ θbar K C hC hθ u hu := by
  have metric := F.pullback_metric h hA hD
  let O := Centered.kahlerOperators g A D θ θbar
  let M := F.atlas h hA hD
  let R := F.realization h hA hD
  let H := C.sectionFrames hC hθ u hu
  let Θ := C.sectionHiggs hC hθ u hu
  have hM := F.smooth h hA hD
  refine ⟨C.sectionHiggs_structure hC hθ u hu,hA,hD,F,h,hs,hm,
    M.covariant_laws hM hm (fun i => (F.chart i).invReal),metric,?_⟩
  intro i s hi
  let U := F.chart i
  let t := U.base s
  have ht : t ∈ (M.baseChart i).target := U.base.map_source hi
  have ha := M.adapted i t ht
  have h₀ := hp i s hi
  refine ⟨R.pullback_local (i := i) hi, M.signed_equations hm i ht, ?_, ?_,
    fun v => ⟨M.recover_chern hm i ht v, M.recover_field hm i ht v⟩, ?_, ?_, h₀.2, ?_⟩
  · intro v w a
    exact (M.flatMatrix_curvature hm i ht v w a).trans (h₀.1 v w a)
  · intro v
    rw [map_neg,← sub_eq_add_neg,← sub_eq_add_neg]
    rfl
  · intro p hv
    let V := C.product hC (u.map p)
    refine ⟨U.mixed_smooth V hi hv, ?_, U.mixed_dbar hi O C hC (u.map p) hv ha hu⟩
    intro a
    have e : R.frameEquiv (i := i) hi a = U.product.frame (U.source s hi) a :=
      F.frame_agree h hA hD hi a
    exact (congrArg (jet (U.mixedChange V) t) e).trans
      ((U.mixed_frame V hi hv a).trans (congrArg Prod.snd (H.identify_local p s hv a)).symm)
  · intro b a
    obtain ⟨x,rfl⟩ := (H.identify s).surjective a
    have ev : U.product.baseFrame hi b = M.velocity i s b :=
      base_deriv_real ((U.product.base_hol hi).mdifferentiableAt two_ne_zero)
        ((U.product.baseAt hi).mdifferentiableAt (by simp)) b
    change R.frameEquiv (i := i) hi ((H.identify s).symm (-(Θ s b (H.identify s x)))) =
      field (M.flatMatrix i) (M.velocity i s b) t
        (R.frameEquiv (i := i) hi ((H.identify s).symm (H.identify s x)))
    have e : Θ s b (H.identify s x) =
        H.identify s ((C.higgsCharts hC u hθ).globalField hu s b x) :=
      C.sectionHiggs_apply hC hθ u hu s b x
    rw [e, map_neg, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_neg,
      M.recover_field hm i ht,neg_apply,← ev]
    have er (y : P.T10 (u.map s)) : R.frameEquiv (i := i) hi y =
        U.product.frame (U.source s hi) y := F.frame_agree h hA hD hi y
    rw [er,er]
    exact congrArg Neg.neg (U.mixed_theta_read hi O C hC (u.map s) (C.mem _) hθ hu ha b x)
  · intro σ W hσ v G
    exact (R.verticalCovariant_read hM hm σ s i hi hσ v).trans
      (h₀.2 (M.velocity i s v) (M.coefficients W i) G).symm

end NonlinearBKNMorphism.HarmonicMetric
