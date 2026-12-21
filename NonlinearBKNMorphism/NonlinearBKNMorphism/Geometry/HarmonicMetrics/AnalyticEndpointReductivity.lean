import NonlinearBKNMorphism.Geometry.Mabuchi.PolarizedHarmonicTarget
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticEndpointMetrics

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace NzLean.NonlinearHarmonicMetrics.Definition520
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace ReductiveGroup.AnalyticPresentation
variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

/-- Bound the imaginary exponential by applying the holomorphic strip
estimate to the affine coordinates. Escape with bounded imaginary exponential
would give a real limiting one-parameter group with constant coordinates. -/
theorem imaginary_proper
    (c : ExpChart p.G.carrier p.G.model)
    (K : Subgroup p.G.carrier) (hK : IsCompact (K : Set p.G.carrier))
    (hol : MDifferentiable 𝓘(ℂ,p.G.model) 𝓘(ℂ,p.G.model) c.exp)
    (ha : ∀ (X : p.G.model) (z w : ℂ),
      c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X)) :
    imaginaryBound c K := by
  let j := fun g => R.coord (p.e.symm g)
  have hj : Continuous j := p.embedding.continuous
  apply imaginaryBound_of_escape c K hK
  intro B hB X t v hX _ ht hv _ he s
  let F := fun (i : ℕ) (z : ℂ) => j (c.exp (z • X i))
  have hd (i : ℕ) : Differentiable ℂ (F i) := by
    intro z
    have h₁ : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,p.G.model) (fun w : ℂ => w • X i) z :=
      mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.smul
        (differentiableAt_const (X i)))
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((p.analytic.mdifferentiable (by simp)) _).comp z ((hol _).comp z h₁))
  have hb (W : Set p.G.carrier) (hW : IsCompact W) :
      ∃ C : ℝ, ∀ i z, c.exp (z • X i) ∈ W → ‖F i z‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hW.image hj).isBounded.exists_norm_le
    exact ⟨C,fun i z h => hC _ (mem_image_of_mem _ h)⟩
  have hlim := exponentialStrip c K hK ha B hB X t hX ht he F hd hb (s : ℂ)
  have hz : ∀ i, F i 0 = j 1 := by intro i; simp only [F,zero_smul,c.exp_zero]
  have hs : Tendsto (fun i => F i (s : ℂ)) atTop (𝓝 (j (c.exp (s • v)))) := by
    rw [← Complex.coe_smul]
    exact (hj.comp hol.continuous).continuousAt.tendsto.comp (hv.const_smul (s : ℂ))
  simp only [hz] at hlim
  have hconst : Tendsto (fun _ : ℕ => j 1) atTop (𝓝 (j 1)) := tendsto_const_nhds
  apply p.embedding.injective
  exact sub_eq_zero.mp (tendsto_nhds_unique (hs.sub hconst) hlim)

/-- Produce the finite central quotient required by the analytic
Donaldson–Corlette and Simpson theorems directly from the compact form. -/
theorem intrinsic_reductive (hconn : IsConnected (range R.coord))
    (K : Subgroup p.G.carrier) (hk : CompactRealFormVelocity p.G K) :
    IsComplexReductive p.G.model p.G.carrier := by
  let _ : ConnectedSpace p.G.carrier := p.connected hconn
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart p.G.model p.G.carrier
  apply intrinsicReductivity p.G
  apply reductive_of_proper_imaginary (G := p.G) c K hk.1 hd hol di _ (p.imaginary_proper c K hk.1 hol ha)
  have hvel (x : p.G.model) : subgroupVelocity p.G K x ↔ x ∈ compactLie c K hk.1 := by
    rw [orbitVelocity_iff p.G K hk.1,← lie_eq_subgroupLie (G := p.G) c K hk.1 hd hol ha]
    rfl
  apply top_unique
  intro v _
  obtain ⟨⟨x,y⟩,⟨hx,hy,he⟩,_⟩ := hk.2 v
  exact Submodule.mem_sup.mpr ⟨x,(hvel x).mp hx,Complex.I • y,
    ⟨y,(hvel y).mp hy,rfl⟩,he.symm⟩

end ReductiveGroup.AnalyticPresentation

theorem ReductiveOfKahlerType.analyticReductive {B : KahlerBase.{0}}
    (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation) :
    IsComplexReductive p.G.model p.G.carrier := by
  let _ := X.analyticAction p
  obtain ⟨ωY,_,hK⟩ := X.analyticMetric p
  exact p.intrinsic_reductive X.connected _ hK.velocity

end NzLean.NonlinearHarmonicMetrics.Definition520
end
