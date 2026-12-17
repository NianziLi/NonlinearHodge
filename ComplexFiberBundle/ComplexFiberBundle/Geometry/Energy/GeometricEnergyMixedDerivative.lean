import ComplexFiberBundle.Geometry.Energy.GeometricHorizontalEnergy
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Set Filter Complex
open scoped Topology ContDiff Manifold
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {H : Charts G Z η} {e : η}
variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Mixed

variable {j : CurveAtlas S κ} [IsTopologicalGroup G]
  [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable [ConnectedSpace S]
open scoped Classical

theorem geometric_mixed (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) (ξ : RealTangent j) :
    HasFDerivAt (chartPull C (fiberHorizontal10 pr hc ξ))
      ((2 : ℂ) • ((quarterIntegral ξ).comp
        (dQuadratic (j := j) pr hc C t)).toContinuousLinearMap) t.val := by
  refine ((dQuadratic_spec (j := j) pr hc C t (quarterIntegral ξ)).const_smul (2:ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [C.openD.mem_nhds t.property] with y hy
  simp [chartPull,hy,fiberHorizontal10_eq,smul_eq_mul,fiberHamiltonian]

theorem geometric_mixed_value (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) (ξ : RealTangent j)
    (v : Coord C.D.dim) :
    fderiv ℂ (chartPull C (fiberHorizontal10 pr hc ξ)) t.val v =
      (1/2 : ℂ) * functional ξ (dQuadratic (j := j) pr hc C t v) := by
  rw [(geometric_mixed pr hc C t ξ).fderiv]
  change (2:ℂ) * ((1/4:ℂ) * functional ξ (dQuadratic (j := j) pr hc C t v)) = _
  ring

theorem geometric_mixed_transition (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C B : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) (s : B.D.Pts)
    (he : C.c t = B.c s) (ξ : RealTangent j) (v : Coord C.D.dim) :
    fderiv ℂ (chartPull C (fiberHorizontal10 pr hc ξ)) t.val v =
      fderiv ℂ (chartPull B (fiberHorizontal10 pr hc ξ)) s.val
        (fderiv ℂ (C.transition B) t.val v) := by
  rw [geometric_mixed_value,geometric_mixed_value,dQuadratic_transition pr hc C B t s he]

theorem geometric_all_velocities (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) (v : Coord C.D.dim) :
    ∃ γ : ℂ → C.D.Pts, γ 0 = t ∧ HasDerivAt (fun s => (γ s).val) v 0 ∧
      ∀ ξ : RealTangent j, HasDerivAt (fun s => fiberHorizontal10 pr hc ξ (C.c (γ s)))
        ((1/2 : ℂ) * functional ξ (dQuadratic (j := j) pr hc C t v)) 0 := by
  let l (s : ℂ) := t.val + s • v
  have h0 : l 0 = t.val := by simp [l]
  have hl : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add t.val
  let γ (s : ℂ) : C.D.Pts := if h : l s ∈ C.D.region then ⟨l s,h⟩ else t
  have hg : (fun s => (γ s).val) =ᶠ[𝓝 0] l := by
    filter_upwards [hl.continuousAt (C.openD.mem_nhds (show l 0 ∈ C.D.region by rw [h0]; exact t.property))] with s hs
    simp [γ,show l s ∈ C.D.region from hs]
  have hγ := hl.congr_of_eventuallyEq hg
  have hγ₀ : γ 0 = t := Subtype.ext (hg.self_of_nhds.trans h0)
  refine ⟨γ,hγ₀,hγ,?_⟩
  intro ξ
  have hd := (geometric_mixed pr hc C t ξ).differentiableAt.hasFDerivAt
  rw [← hγ₀] at hd
  have h := hd.comp_hasDerivAt 0 hγ
  rw [hγ₀,geometric_mixed_value] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    (chartPull_val C (fiberHorizontal10 pr hc ξ) (γ s)).symm)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
