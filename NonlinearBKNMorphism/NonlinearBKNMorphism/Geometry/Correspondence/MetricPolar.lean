import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyExistence
import NonlinearBKNMorphism.Geometry.Correspondence.RicciGenerator
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticEndpointReductivity

/-!
# Polar factorization in the original matrix coordinates

The analytic Cartan decomposition gives a compact factor and an
imaginary exponential. The power limit identifies the latter with the
matrix exponential in the monodromy representation.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

theorem imaginary_parameter (G : ReductiveGroup) (H : Subgroup G.Points)
    (f : ℂ → G.Points) (h0 : f 0 = 1) (ha : ∀ z w, f (z + w) = f z * f w)
    (hh : ∀ t : ℝ, f t ∈ H) (hd : Differentiable ℂ (G.coord ∘ f)) :
    ∃ v : G.Lie, G.Tangent H v.val ∧ G.param 1 (Complex.I • v) = f Complex.I := by
  let d := deriv (G.coord ∘ f) 0
  have ht : G.Tangent H d := by
    refine ⟨fun t => f t,by simpa using h0,hh,?_⟩
    simpa [d,Function.comp_def] using RicciGenerator.real_line (hd 0).hasDerivAt 1
  let v : G.Lie := ⟨d,G.tangent_ambient H ht⟩
  refine ⟨v,ht,?_⟩
  let c : ℝ → G.MatrixCarrier := fun t => f (t • Complex.I)
  have hc : HasDerivAt (G.embed ∘ c) (Complex.I • v).val 0 :=
    RicciGenerator.real_line (hd 0).hasDerivAt Complex.I
  have hc0 : c 0 = 1 := by
    change f ((0 : ℝ) • Complex.I) = 1
    rw [zero_smul,h0]
  have h := G.real_exp_limit (Complex.I • v) c hc0 hc 1
  have hn (n : ℕ) (z : ℂ) : f (n • z) = f z ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul,ha,ih,pow_succ]
  have hl : Tendsto (fun n : ℕ => c (1 * (n : ℝ)⁻¹) ^ n) atTop
      (𝓝 (show G.MatrixCarrier from f Complex.I)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    change f Complex.I = f ((1 * (n : ℝ)⁻¹) • Complex.I) ^ n
    rw [← hn,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,one_mul,
      mul_inv_cancel₀ (by exact_mod_cast hn0.ne'),one_smul]
  rw [Complex.ofReal_one,one_smul] at h
  have eq := tendsto_nhds_unique h hl
  exact eq

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)

/-- Polar decomposition relative to the original compact metric stabilizer. -/
theorem polar (a : L.G.Points) :
    ∃ v : L.G.Lie, L.G.Tangent m.group v.val ∧
      ∃ k : m.group, a = L.G.param 1 (Complex.I • v) * k.val := by
  obtain ⟨p⟩ := L.G.analyticPresentation
  let _ : ConnectedSpace p.G.carrier := p.connected L.connected
  let _ : LocallyCompactSpace p.G.carrier := ChartedSpace.locallyCompactSpace p.G.model p.G.carrier
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart p.G.model p.G.carrier
  let H := m.presentedGroup p
  have hk := m.presented_compact p
  have hvel (x : p.G.model) : subgroupVelocity p.G H x ↔ x ∈ compactLie c H hk.1 := by
    rw [orbitVelocity_iff p.G H hk.1,← lie_eq_subgroupLie (G := p.G) c H hk.1 hd hol ha]
    rfl
  have span : compactLie c H hk.1 ⊔ imaginary (compactLie c H hk.1) = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨⟨x,y⟩,⟨hx,hy,he⟩,_⟩ := hk.2 v
    exact Submodule.mem_sup.mpr ⟨x,(hvel x).mp hx,Complex.I • y,
      ⟨y,(hvel y).mp hy,rfl⟩,he.symm⟩
  have hm := (contMDiff_mul 𝓘(ℂ,p.G.model) ⊤ (G := p.G.carrier)).mdifferentiable (by simp)
  have hR := (compactCartanMaximum c H hk.1 hm hol di span
    (p.imaginary_proper c H hk.1 hol ha)).1 (1 : H)
  have hc : p.e a ∈ connectedComponent ((1 : H) : p.G.carrier) := by
    exact isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨⟨X,k⟩,he⟩ := hR hc
  change c.exp (Complex.I • (X : p.G.model)) * (k : p.G.carrier) = p.e a at he
  let f := fun z : ℂ => p.e.symm (c.exp (z • (X : p.G.model)))
  have hh (t : ℝ) : f t ∈ m.group := by
    apply (m.mem_presentedGroup p _).mp
    rw [Complex.coe_smul]
    exact X.property t
  have hd' : Differentiable ℂ (L.G.coord ∘ f) := by
    intro z
    have h₁ : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,p.G.model) (fun w : ℂ => w • (X : p.G.model)) z :=
      mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.smul
        (differentiableAt_const (X : p.G.model)))
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((p.analytic.mdifferentiable (by simp)) _).comp z ((hol _).comp z h₁))
  obtain ⟨v,hv,hf⟩ := L.G.imaginary_parameter m.group f (by simp [f,c.exp_zero])
    (fun z w => by simp only [f,ha,map_mul]) hh hd'
  refine ⟨v,hv,⟨p.e.symm k,(m.mem_presentedGroup p _).mp k.property⟩,?_⟩
  rw [hf]
  exact (p.e.symm_apply_apply a).symm.trans
    ((congrArg p.e.symm he.symm).trans (map_mul p.e.symm _ _))

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
