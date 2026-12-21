import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedPatchCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open MarkedGluing MarkedPoints MarkedPatch

universe u v

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
  {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

def area (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

def complexFrames (_ : X) : Set (ℂ × ℂ) := {v | 0 < area v.1 v.2}

theorem area_mul (z w a : ℂ) :
    area (z * a) (w * a) = Complex.normSq a * area z w := by
  simp only [area,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem hol_smooth {f : X ≃ₜ Y} (hf : HolomorphicMap f) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f := by
  intro x
  exact contMDiffAt_iff.mpr ⟨f.continuous.continuousAt,
    ((hf x).contDiffAt.restrict_scalars ℝ).contDiffWithinAt⟩

/-- Positivity of the image columns implies positivity of the original
columns. This direction only needs nonnegativity of the squared modulus. -/
theorem positive_of_image {f : X ≃ₜ Y} (hf : HolomorphicMap f)
    {p : Plane → X} (hp : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ p 0)
    (h : PositiveGerm complexFrames (fun z => f (p z))) :
    PositiveGerm complexFrames p := by
  let u := chartAt ℂ (p 0)
  let v := chartAt ℂ (f (p 0))
  let r := u ∘ p
  let g := v ∘ f ∘ u.symm
  have hd : ContDiffAt ℝ ∞ r 0 :=
    (contMDiffAt_iff_target.mp hp).2.contDiffAt
  have ha : AnalyticAt ℂ g (r 0) := hf (p 0)
  have he : v ∘ f ∘ p =ᶠ[𝓝 0] g ∘ r := by
    filter_upwards [hp.continuousAt (u.open_source.mem_nhds (mem_chart_source ℂ (p 0)))]
      with t ht
    change v (f (p t)) = v (f (u.symm (u (p t))))
    rw [u.left_inv ht]
  have hf' := ((ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp 0
    (hd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
  change 0 < area (fderiv ℝ (v ∘ f ∘ p) 0 (1,0)) (fderiv ℝ (v ∘ f ∘ p) 0 (0,1)) at h
  rw [hf'.fderiv] at h
  change 0 < area ((fderiv ℝ r 0 (1,0)) * deriv g (r 0))
    ((fderiv ℝ r 0 (0,1)) * deriv g (r 0)) at h
  rw [area_mul] at h
  exact pos_of_mul_pos_right h (Complex.normSq_nonneg _)

theorem preserves_positive {f : X ≃ₜ Y} (hf : HolomorphicMap f)
    (hi : HolomorphicMap f.symm) {p : Plane → X}
    (hp : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ p 0) :
    PositiveGerm complexFrames (fun z => f (p z)) ↔ PositiveGerm complexFrames p := by
  refine ⟨positive_of_image hf hp,fun h => ?_⟩
  apply positive_of_image hi ((hol_smooth hf _).comp 0 hp)
  simpa only [Function.comp_apply,f.symm_apply_apply] using h

/-- A smooth marking preserving the specified orientation on the reference
surface and the complex orientation on the curve. -/
structure DirectMark (o : SurfaceOrientation S) (m : S ≃ₜ X) : Prop where
  smooth : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ m
  inverse : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Plane) ∞ m.symm
  preserves : ∀ p : Plane → S, ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ p 0 →
    (PositiveGerm complexFrames (fun z => m (p z)) ↔ PositiveGerm o.frames p)

theorem change_of_marks {m : S ≃ₜ X} {n : S ≃ₜ Y}
    (hm : DirectMark o m) (hn : DirectMark o n) {f : X ≃ₜ Y}
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    ∃ a : DirectDiffeo o, ∀ s, f (m s) = n (a.e s) := by
  let r := (m.trans f).trans n.symm
  have hs : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ r :=
    hn.inverse.comp ((hol_smooth hf).comp hm.smooth)
  have hinv : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ r.symm :=
    hm.inverse.comp ((hol_smooth hi).comp hn.smooth)
  refine ⟨⟨r.toEquiv,hs,hinv,?_⟩,fun s => (n.apply_symm_apply _).symm⟩
  intro p hp
  have he : (fun z => n (r (p z))) = (fun z => f (m (p z))) :=
    funext fun z => n.apply_symm_apply _
  have h := hn.preserves _ ((hs _).comp 0 hp)
  change PositiveGerm complexFrames (fun z => n (r (p z))) ↔ _ at h
  rw [he] at h
  exact h.symm.trans ((preserves_positive hf hi ((hm.smooth _).comp 0 hp)).trans
    (hm.preserves p hp))

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
end
