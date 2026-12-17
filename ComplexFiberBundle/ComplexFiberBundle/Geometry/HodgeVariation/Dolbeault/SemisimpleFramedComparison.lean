import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothComparison
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy

/-! # From framed monodromy to the relative moduli comparison -/

noncomputable section

open Filter Set
open scoped Topology ContDiff Manifold

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {E B V X S W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace W] [ChartedSpace V W]

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,V)
local notation "IP" => ModelWithCorners.prod IB IF

variable {A C : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]

/-- Local data for the character-variety chart of the relative comparison.
The chart equality supplies the geometric identification of the framed
monodromy with the chosen moduli coordinates. -/
structure FramedComparisonAt (F : X ≃ₜ S × W) (x : X) (A C : Type*)
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] where
  base : E → B
  base_analytic : AnalyticAt ℝ base (chartAt E x x)
  connection : E → C
  connection_analytic : AnalyticAt ℝ connection (chartAt E x x)
  loopCount : ℕ
  loops : Fin loopCount → List (C →L[ℝ] C(RelativeHolonomy.Time,A))
  quotientCoordinates : (Fin loopCount → A) → V
  quotient_analytic : AnalyticAt ℝ quotientCoordinates (fun i =>
    RelativeHolonomy.pathTransport ((loops i).map fun L => L (connection (chartAt E x x))))
  chart_eq :
    (chartAt (ModelProd B V) (F x) ∘ F ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)]
      fun p => (base p, quotientCoordinates (fun i =>
        RelativeHolonomy.pathTransport ((loops i).map fun L => L (connection p))))

omit [FiniteDimensional ℝ E] in
/-- An analytic chart representative of a comparison over the base
gives a real-analytic map of the two total spaces. -/
theorem contMDiffAt_of_analytic_comparison_chart
    {F : X ≃ₜ S × W} {x : X} {base : E → B} {fiber : E → V}
    (baseAnalytic : AnalyticAt ℝ base (chartAt E x x))
    (fiberAnalytic : AnalyticAt ℝ fiber (chartAt E x x))
    (chartEq : (chartAt (ModelProd B V) (F x) ∘ F ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)]
      fun p => (base p,fiber p)) : ContMDiffAt IX IP ω F x := by
  letI : ChartedSpace (B × V) (S × W) :=
    inferInstanceAs (ChartedSpace (ModelProd B V) (S × W))
  rw [← modelWithCornersSelf_prod]
  apply contMDiffAt_iff.mpr
  refine ⟨F.continuous.continuousAt,?_⟩
  have h := ((baseAnalytic.prod fiberAnalytic).congr chartEq.symm).contDiffAt (n := ω)
  simpa [mfld_simps] using! h.contDiffWithinAt (s := range IX)

omit [FiniteDimensional ℝ E] in
/-- Analytic dependence of the flat connection and of the character
coordinates gives analyticity of the comparison in the manifold charts. -/
theorem FramedComparisonAt.contMDiffAt {F : X ≃ₜ S × W} {x : X}
    (localData : FramedComparisonAt (E := E) (B := B) (V := V) F x A C) : ContMDiffAt IX IP ω F x := by
  have monodromy := RelativeHolonomy.analyticAt_monodromyCoordinates
    localData.connection_analytic localData.loops
  have target := localData.quotient_analytic.comp
    (f := fun p i => RelativeHolonomy.pathTransport
      ((localData.loops i).map fun L => L (localData.connection p))) monodromy
  exact contMDiffAt_of_analytic_comparison_chart localData.base_analytic target localData.chart_eq

/-- The relative comparison in Lemma 6.31 is a real-analytic
diffeomorphism when its chart representatives are supplied by analytic
framed monodromy and its vertical derivatives are invertible. -/
def analyticBundleComparison_of_framedMonodromy
    (f : X → S) (F : X ≃ₜ S × W)
    (over : ∀ x, (F x).1 = f x)
    (localData : ∀ x, FramedComparisonAt (E := E) (B := B) (V := V) F x A C)
    (onto : ∀ x, Function.Surjective (mfderiv IX IB f x))
    (fiber : ∀ x, Function.Bijective (fun v : LinearMap.ker (mfderiv IX IB f x).toLinearMap =>
      (mfderiv IX IP F x v.val).2)) :
    Diffeomorph IX IP X (S × W) ω :=
  analyticBundleComparison f F over (fun x => (localData x).contMDiffAt) onto fiber

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
