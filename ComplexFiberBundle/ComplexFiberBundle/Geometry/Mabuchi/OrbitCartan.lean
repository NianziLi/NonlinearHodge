import ComplexFiberBundle.Geometry.Mabuchi.OrbitCartanBridge
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedHarmonicTarget
import ComplexFiberBundle.Algebra.LieGroups.CartanCoordinatesReduction
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private regularChart globalProduct from ComplexFiberBundle.Algebra.LieGroups.CartanCoordinatesReduction

section Paths
variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {P : LieChart J E}

theorem orbitCartan_scale (K : Subgroup J) (D : P.Exponential) (g : J)
    (ξ : P.lie K) (t : ℝ) :
    cartanPath K D g (P.axisMap K (t • ξ)) 1 = cartanPath K D g (P.axisMap K ξ) t := by
  rw [cartanPath,cartanPath,map_smul,one_smul]

theorem orbitCartan_joint [FiniteDimensional ℝ E]
    (K : Subgroup J) (D : P.Exponential) (g : J) (h : Continuous D.exp) :
    Continuous (fun p : P.lie K × ℝ => g * D.exp (p.2 • P.axisMap K p.1)) ∧
    Continuous (fun p : P.lie K × ℝ => cartanPath K D g (P.axisMap K p.1) p.2) := by
  have hi := (P.axisMap K).continuous_of_finiteDimensional
  have hc : Continuous (fun p : P.lie K × ℝ => g * D.exp (p.2 • P.axisMap K p.1)) :=
    continuous_const.mul (h.comp (continuous_snd.smul (hi.comp continuous_fst)))
  exact ⟨hc,QuotientGroup.continuous_mk.comp hc⟩

end Paths

/-- In any compatible centered orbit chart, the group exponential is
continuous and the imaginary velocities at the base point exhaust the
homogeneous orbit at unit time. -/
theorem orbitCartan (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier]
    (K : Subgroup G.carrier) (hf : IsConnectedCompactForm G K) (P : LieChart G.carrier G.model)
    (hr : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (hc : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0) (D : P.Exponential) :
    Continuous D.exp ∧
    Function.Surjective (fun ξ : P.lie K => cartanPath K D 1 (P.axisMap K ξ) 1) := by
  let _ : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := Submersion.underlyingRealManifold
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have hG := intrinsicReductivity G hf.1
  obtain ⟨c,graph,_,hol,di⟩ := regularChart hG
  have df : DifferentiableAt ℂ (fun z => c.exp.symm (P.e.symm z)) 0 := by
    have d : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm (P.e.symm 0) := by
      rw [P.symm_zero]
      exact di.self_of_nhds
    exact mdifferentiableAt_iff_differentiableAt.mp
      (d.comp 0 (hc.mdifferentiableAt (by simp)))
  have dg : DifferentiableAt ℝ (fun z => P.e (c.exp z)) 0 := by
    have d : MDifferentiableAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) c.exp 0 := by
      have h₀ := hol 0
      rw [mdifferentiableAt_iff] at h₀ ⊢
      exact ⟨h₀.1,h₀.2.restrictScalars ℝ⟩
    have e : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ P.e (c.exp 0) := by
      rw [c.exp_zero]
      exact contMDiffAt_of_mem_maximalAtlas hr P.one_mem
    exact mdifferentiableAt_iff_differentiableAt.mp ((e.mdifferentiableAt (by simp)).comp 0 d)
  obtain ⟨A,hA,hB⟩ := OrbitCartan.compare P c df dg K hf.2.1.1 D
  have span : CompactSpans G.model K := by
    obtain ⟨_,L,hL,_,hs⟩ := hf.2.2.1
    intro Z
    have hz : Z ∈ L ⊔ NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank.imaginary L :=
      hs.symm ▸ (show Z ∈ (⊤ : Submodule ℝ G.model) from Submodule.mem_top)
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,he⟩ := Submodule.mem_sup.mp hz
    rw [← hL]
    exact ⟨b,hb,a,ha,(add_comm _ _).trans he⟩
  constructor
  · rw [funext hA]
    exact hol.continuous.comp A.continuous
  · intro q
    obtain ⟨u,v,_,_,hp⟩ := globalProduct hG K hf.2.1 c graph hol di span (rep q)
    obtain ⟨ξ,hξ⟩ := hB (u (rep q))
    refine ⟨ξ,?_⟩
    simp only [cartanPath,one_smul,one_mul,hA]
    change project K (c.exp (A (Complex.I • (ξ : G.model)))) = q
    rw [map_smul,hξ]
    apply Eq.trans _ (project_rep q)
    apply (project_eq K _ _).mpr
    have he := hp.self_of_nhds
    exact (show (c.exp (Complex.I • (u (rep q) : G.model)))⁻¹ * rep q =
        (v (rep q) : G.carrier) from inv_mul_eq_iff_eq_mul.mpr he.symm).symm ▸ (v (rep q)).property

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
