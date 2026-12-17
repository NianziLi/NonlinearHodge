import ComplexFiberBundle.Geometry.HodgeVariation.ActualBranchChart
import ComplexFiberBundle.Geometry.HodgeVariation.OpenBaseDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.IsomonodromyDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.ProductChart OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates

variable {R : RadialCoordinates A genus L s} (ss : SemisimpleGroup G)
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    {H : R.actual ss ≃ Part L A R.N.domain}
    {s₀ : S} {T : HolProduct L A s₀}
    {C : GeometricChart (R.actualPlots ss)} {x : C.D.Pts}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts} {r : S}
    {δ : bundleLabels A genus L s ss} {B : GeometricChart (R.relativeBranch ss c δ)}
    {b : B.D.Pts} {z : Coord C.D.dim → Coord B.D.dim}
    {P : Coord B.D.dim → Coord (R.M.dim (B.c b).1)}

/-- The first component of the actual Gauss–Manin velocity is the
differential of the branch projection followed by the change from the
restricted analytic base to the projective family coordinates. -/
theorem Compatible.branch_velocity (hc : R.Compatible c)
    (k : ProductGerm H T C x D d₀ r)
    (hp : ∀ y, (H y).val.val.1 = R.projection ss y)
    (hr : r = R.projection ss (C.c x))
    (hz : z x.val = b.val) (dz : AnalyticAt ℂ z x.val)
    (he : ∀ᶠ t in 𝓝 x.val, z t ∈ B.D.region ∧
      hc.toMarked ss (coord C x t) = Sigma.mk δ (coord B b (z t)))
    (hP : ProjectionAt Sigma.fst R.M B b P) :
    ∃ J : Coord (R.M.dim (B.c b).1) ≃ₗ[ℂ] Coord (A.baseDimension r),
      ∀ v, (k.E v).1 = J (fderiv ℂ P b.val (fderiv ℂ z x.val v)) := by
  have hb : ∀ᶠ t in 𝓝 x.val,
      R.projection ss (coord C x t) = (coord B b (z t)).1.val := by
    filter_upwards [he] with t ht
    exact congrArg (fun y : R.dolbeault ss c => y.2.1.val) ht.2
  have h₀ : r = (B.c b).1.val := by
    have ha := hb.self_of_nhds
    rw [hz,coord_self,coord_self] at ha
    exact hr.trans ha
  clear hr
  subst r
  obtain ⟨F,dF,hF,eF⟩ := base_coordinate_change R.N.isOpen R.hol R.basePlots (B.c b).1
  let J := LinearEquiv.ofBijective (fderiv ℂ F (R.M.c (B.c b).1 (B.c b).1)).toLinearMap hF
  have tg : Tendsto z (𝓝 x.val) (𝓝 b.val) := by
    rw [← hz]
    exact dz.continuousAt.tendsto
  have eq : (fun t => (k.Z t).1) =ᶠ[𝓝 x.val] F ∘ (P ∘ z) := by
    filter_upwards [hb,tg.eventually hP.near,k.reads] with t ht ha hk
    obtain ⟨u,w,hu,hu',_,eZ⟩ := hk
    change (k.Z t).1 = F (P (z t))
    rw [ha.2.2,eF _ ha.2.1,eZ]
    dsimp only
    rw [T.base_eq,hp]
    have h : coord C x t = C.c u := by rw [← hu',coord,ret_val]
    rw [← h,ht]
  have hP' : HasFDerivAt P (fderiv ℂ P b.val) (z x.val) := by
    rw [hz]
    exact hP.1.differentiableAt.hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℂ F (R.M.c (B.c b).1 (B.c b).1))
      ((P ∘ z) x.val) := by
    rw [Function.comp_apply,hz,hP.center]
    exact dF.hasFDerivAt
  have hd := hF'.comp x.val (hP'.comp x.val dz.differentiableAt.hasFDerivAt)
  have ha := k.diff.hasFDerivAt.fst.unique ((hd.restrictScalars ℝ).congr_of_eventuallyEq eq)
  refine ⟨J,fun v => ?_⟩
  have hv := DFunLike.congr_fun ha v
  change (fderiv ℝ k.Z x.val v).1 = J (fderiv ℂ P b.val (fderiv ℂ z x.val v)) at hv
  rw [k.velocity] at hv
  exact hv

end RadialCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
