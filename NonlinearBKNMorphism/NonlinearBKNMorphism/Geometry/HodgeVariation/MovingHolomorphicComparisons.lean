import NonlinearBKNMorphism.Geometry.HodgeVariation.HolomorphicLimitCriteria
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {A B R : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace R]
  {S : Type v} [TopologicalSpace S]

def coordinate (C : A → Curve.{u,v} S) (e : ∀ a, OpenPartialHomeomorph (C a).X ℂ)
    (z : A × S) := e z.1 ((C z.1).mark z.2)

def lift (C : A → Curve.{u,v} S) (e : ∀ a, OpenPartialHomeomorph (C a).X ℂ)
    (z : A × ℂ) := (C z.1).mark.symm ((e z.1).symm z.2)

/-- Local relative holomorphic coordinates written in the fixed product
surface. Only joint continuity in the base and fiber is used. -/
def MovingCharts (C : A → Curve.{u,v} S) : Prop :=
  ∀ a s, ∃ e : ∀ b, OpenPartialHomeomorph (C b).X ℂ,
    (∀ᶠ z : A × S in 𝓝 (a,s),
      Adapted (e z.1) ((C z.1).mark z.2) ∧ ContinuousAt (coordinate C e) z) ∧
    (∀ᶠ z : A × ℂ in 𝓝 (a,coordinate C e (a,s)),
      z.2 ∈ (e z.1).target ∧ ContinuousAt (lift C e) z)

variable {C : A → Curve.{u,v} S} {D : B → Curve.{u,v} S}
  {a : R → A} {b : R → B} (f : ∀ r, (C (a r)).X ≃ₜ (D (b r)).X)

/-- Holomorphicity is closed in jointly continuous families of comparisons
when the two curve families admit continuously moving coordinates. -/
theorem holomorphic_closed (hc : MovingCharts C) (hd : MovingCharts D)
    (ha : Continuous a) (hb : Continuous b)
    (hf : Continuous (fun z : R × S =>
      (D (b z.1)).mark.symm (f z.1 ((C (a z.1)).mark z.2)))) :
    IsClosed {r | HolomorphicMap (f r)} := by
  apply isClosed_iff_frequently.mpr
  intro r hr x
  let s := (C (a r)).mark.symm x
  let t := (D (b r)).mark.symm (f r x)
  obtain ⟨U,hU,hU'⟩ := hc (a r) s
  obtain ⟨V,hV,_⟩ := hd (b r) t
  have hs : (C (a r)).mark s = x := Homeomorph.apply_symm_apply _ _
  have ht : (D (b r)).mark t = f r x := Homeomorph.apply_symm_apply _ _
  have hu : Adapted (U (a r)) x := hs ▸ (hU.self_of_nhds).1
  have hv : Adapted (V (b r)) (f r x) := ht ▸ (hV.self_of_nhds).1
  apply (adapted_iff hu hv).mp
  let z₀ := U (a r) x
  change ∀ᶠ z : A × ℂ in 𝓝 (a r,U (a r) ((C (a r)).mark s)), _ at hU'
  rw [hs] at hU'
  let k := fun z : R × ℂ => (a z.1,z.2)
  let w := fun z : R × ℂ => lift C U (k z)
  let g := fun y : R × S => (D (b y.1)).mark.symm (f y.1 ((C (a y.1)).mark y.2))
  let l := fun z : R × ℂ => (a z.1,w z)
  let m := fun z : R × ℂ => (b z.1,g (z.1,w z))
  have hk : Continuous k := (ha.comp continuous_fst).prodMk continuous_snd
  have hw : ∀ᶠ z in 𝓝 (r,z₀), z.2 ∈ (U (a z.1)).target ∧ ContinuousAt w z := by
    filter_upwards [hk.continuousAt.tendsto.eventually hU'] with z hz
    exact ⟨hz.1,hz.2.comp hk.continuousAt⟩
  have hws : w (r,z₀) = s := congrArg (C (a r)).mark.symm ((U (a r)).left_inv hu.1)
  have hgt : g (r,w (r,z₀)) = t := by
    rw [hws]
    change (D (b r)).mark.symm (f r ((C (a r)).mark s)) = t
    rw [hs]
  have hl : Tendsto l (𝓝 (r,z₀)) (𝓝 (a r,s)) := by
    rw [← hws]
    exact ((ha.comp continuous_fst).continuousAt.prodMk hw.self_of_nhds.2).tendsto
  have hm : ∀ᶠ z in 𝓝 (r,z₀), ContinuousAt m z := by
    filter_upwards [hw] with z hz
    have hg : Continuous g := hf
    have hzg : ContinuousAt (g ∘ (fun x : R × ℂ => (x.1,w x))) z :=
      hg.continuousAt.comp (continuousAt_fst.prodMk hz.2)
    exact (hb.comp continuous_fst).continuousAt.prodMk hzg
  have hmt : Tendsto m (𝓝 (r,z₀)) (𝓝 (b r,t)) := by
    rw [← hgt]
    exact hm.self_of_nhds.tendsto
  let F := fun i => V (b i) ∘ f i ∘ (U (a i)).symm
  have he : (fun z : R × ℂ => F z.1 z.2) = coordinate D V ∘ m := by
    funext z
    simp only [coordinate,m,g,w,lift,k,Function.comp_apply,Homeomorph.apply_symm_apply,F]
  apply analytic_limit (f := F) hr
  filter_upwards [hw,hl.eventually hU,hmt.eventually hV,hm] with z hz h₁ h₂ h₃
  refine ⟨he.symm ▸ h₂.2.comp h₃,fun h => ?_⟩
  let y := (U (a z.1)).symm z.2
  have ey : (C (a z.1)).mark (w z) = y := Homeomorph.apply_symm_apply _ _
  have ez : (D (b z.1)).mark (g (z.1,w z)) = f z.1 y := by
    change (D (b z.1)).mark ((D (b z.1)).mark.symm (f z.1 ((C (a z.1)).mark (w z)))) = _
    rw [Homeomorph.apply_symm_apply,ey]
  have hU₁ : Adapted (U (a z.1)) y := ey ▸ h₁.1
  have hV₁ : Adapted (V (b z.1)) (f z.1 y) := ez ▸ h₂.1
  have H := (adapted_iff hU₁ hV₁).mpr (h y)
  exact ((U (a z.1)).right_inv hz.1) ▸ H

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
