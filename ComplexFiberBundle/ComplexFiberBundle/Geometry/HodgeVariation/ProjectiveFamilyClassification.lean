import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveRegularTrial
import ComplexFiberBundle.Geometry.HodgeVariation.RegularClassification

noncomputable section
open Filter Topology Set ChartedSpace IsManifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open SurfaceMarking DeRhamCharts DeRhamCharts.SliceCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedGluing
  SurfaceMarking.MarkedPoints SurfaceMarking.MarkedSeparation ProductComparison

universe u v w

variable {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]

/-- The complex structures on the marked moduli space and total curve are
chosen simultaneously for all smooth projective families with oriented
smooth trivialization, in every fixed base dimension. -/
def ClassifiesProjective (o : SurfaceOrientation S) (g : ℕ) : Prop :=
  let V := Fin (3*g-3) → ℂ
  let L := V × ℂ
  ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,v} o))
    (_cb : ChartedSpace V ↥(smoothClasses.{u,v} o))
    (_tt : TopologicalSpace (TotalSpace.{u,v} o))
    (_ct : ChartedSpace L (TotalSpace.{u,v} o)),
    T2Space ↥(smoothClasses.{u,v} o) ∧ IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,v} o) ∧
    T2Space (TotalSpace.{u,v} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
    ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) ∧
    ∀ (B : Type w) [TopologicalSpace B] (Y : Type u) [TopologicalSpace Y] [T2Space Y]
      (p : Y → B) (A : SmoothProjectiveCurves p)
      (d : ℕ) (hd : ∀ t, A.baseDimension t = d)
      (hn : ∀ t, Nonempty (CurveFiber p t))
      (m : ∀ b, S ≃ₜ CurveFiber p b),
      let _ := baseCharts A hd
      let _ := totalCharts A hd
      let _ := charts A hn
      (∀ b, DirectMark o (m b)) →
      ContMDiff ((𝓘(ℝ,Base d)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,Base d × ℂ) ∞
        (fun z : B × S => (m z.1 z.2).val) →
      ∀ ρ : Y → S, (∀ b s, ρ (m b s).val = s) →
      ContMDiff 𝓘(ℝ,Base d × ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞ ρ →
      ∃! φ : B → ↥(smoothClasses.{u,v} o), ContMDiff 𝓘(ℂ,Base d) 𝓘(ℂ,V) 1 φ ∧
        ∃! e, MarkedIso (Base d) (Base d × ℂ) L (atlas A hn) m φ e

theorem classify_projective_of_regular {o : SurfaceOrientation S} {g : ℕ}
    (h : ClassifiesRegularTrials.{u,v,w} o g) : ClassifiesProjective.{u,v,w} o g := by
  obtain ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hp,H⟩ := h
  refine ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hp,?_⟩
  intro B _ Y _ _ p A d hd hn m hB hY hX direct smooth ρ inverse inverseSmooth
  let _ := baseRealManifold A hd
  exact H (Base d) (Base d × ℂ) B Y p (atlas A hn) m (projection A hd)
    (regularMark A hd hn o m direct smooth ρ inverse inverseSmooth) (regularTrial A hd hn)

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
end
