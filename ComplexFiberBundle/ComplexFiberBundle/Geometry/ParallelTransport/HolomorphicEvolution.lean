import ComplexFiberBundle.Geometry.ParallelTransport.ChartEvolution
import ComplexFiberBundle.Analysis.ODE.ComplexFlowVariation
import ComplexFiberBundle.Geometry.ParallelTransport.ParallelTransportAlongPaths

/-! Local complex evolution along a real time interval, including the endpoints. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

open ComplexODE

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- In both time directions, a single holomorphic germ propagates
every solution entering a small initial ball. No bounds on neighboring
trajectories are needed away from the restart time. -/
theorem evolution {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (e : OpenPartialHomeomorph Z F) {V : F → F}
    (hv : DifferentiableOn ℂ V e.target) (p : ℝ) {x : Z} (hx : x ∈ e.source) :
    ∃ (I : Set ℝ) (B : Set F) (U : ℝ → ℝ → F → F),
      IsOpen I ∧ p ∈ I ∧ Convex ℝ I ∧ IsOpen B ∧ e x ∈ B ∧
      (∀ s ∈ I, ∀ t ∈ I, ∀ y ∈ B, DifferentiableAt ℂ (U s t) y) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ I →
        ∀ c : ℝ → Z, ContinuousOn c J →
          (∀ r ∈ J, c r ∈ e.source →
            HasDerivWithinAt (fun q => e (c q)) (V (e (c r))) J r) →
          ∀ s ∈ J, c s ∈ e.source → e (c s) ∈ B →
            ∀ t ∈ J, c t ∈ e.source ∧ e (c t) = U s t (e (c s)) := by
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have sm : ContDiffOn ℝ ∞ V e.target :=
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex e.open_target hv).restrict_scalars ℝ
  obtain ⟨K,D,H,hK,hp,hcv,_,hD,hxD,_,uniq⟩ :=
    localChartEvolution e univ isOpen_univ (fun q => V q.2)
      (sm.comp contDiff_snd.contDiffOn fun _ h => h.2) p (mem_univ _) x hx
  obtain ⟨ε,hε,⟨g⟩⟩ := exists_autonomousFlow_near e.open_target hv (e.map_source hx)
  let I := K ∩ ball p (g.radius / 2)
  let B := D ∩ ball (e x) (ε / 4)
  have hI : IsOpen I := hK.inter isOpen_ball
  have hB : IsOpen B := hD.inter isOpen_ball
  have diff (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      ((t - s : ℝ) : ℂ) ∈ ball (0 : ℂ) g.radius := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, ← dist_eq_norm]
    have h := dist_triangle_right t s p
    linarith [mem_ball.mp hs.2, mem_ball.mp ht.2]
  let U (s t : ℝ) (y : F) := g.value (((t-s : ℝ) : ℂ), y)
  refine ⟨I,B,U,hI,⟨hp,mem_ball_self (half_pos g.radius_pos)⟩,
    hcv.inter (convex_ball _ _),hB,⟨hxD,mem_ball_self (by positivity)⟩,?_,?_⟩
  · intro s hs t ht y hy
    have hg := g.holomorphic.differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (show (((t-s : ℝ) : ℂ), y) ∈
        ball (0 : ℂ) g.radius ×ˢ ball (e x) (ε / 4) from ⟨diff s hs t ht,hy.2⟩))
    exact hg.comp y (differentiableAt_const _ |>.prodMk differentiableAt_id)
  intro J hJ hJI c hc dc s hs hcs hBcs t ht
  have sub : J ⊆ K := hJI.trans inter_subset_left
  obtain ⟨hct,eq⟩ := uniq J hJ sub c hc dc s hs hcs hBcs.1 t ht
  let y := e (c s)
  let z (q : ℝ) := e.symm (U s q y)
  have inside (q : ℝ) (hq : q ∈ J) : U s q y ∈ e.target :=
    g.inside _ _ (diff s (hJI hs) q (hJI hq)) hBcs.2
  have dz (q : ℝ) (hq : q ∈ J) : HasDerivAt (fun r => U s r y) (V (U s q y)) q := by
    have line : HasDerivAt (fun r : ℝ => ((r-s : ℝ) : ℂ)) (1 : ℂ) q := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using!
        (Complex.ofRealCLM.hasDerivAt (x := q-s)).scomp q ((hasDerivAt_id' q).sub_const s)
    simpa only [one_smul] using!
      (g.equation _ y (diff s (hJI hs) q (hJI hq)) hBcs.2).scomp q line
  have cz : ContinuousOn z J := e.symm.continuousOn.comp
    (fun r hr => (dz r hr).continuousAt.continuousWithinAt) inside
  have ceq : EqOn (fun q => e (z q)) (fun q => U s q y) J :=
    fun q hq => e.right_inv (inside q hq)
  have zs : z s = c s := by
    dsimp only [z,U]
    rw [sub_self, Complex.ofReal_zero, g.initial _ hBcs.2]
    exact e.left_inv hcs
  have ode (q : ℝ) (hq : q ∈ J) (_ : z q ∈ e.source) :
      HasDerivWithinAt (fun r => e (z r)) (V (e (z q))) J q := by
    rw [show e (z q) = U s q y from ceq hq]
    exact (dz q hq).hasDerivWithinAt.congr ceq (ceq hq)
  have hz := (uniq J hJ sub z cz ode s hs (zs.symm ▸ hcs)
    (by rw [zs]; exact hBcs.1) t ht).2
  rw [zs] at hz
  exact ⟨hct,eq.trans (hz.symm.trans (ceq ht))⟩

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
