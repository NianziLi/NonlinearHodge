import NonlinearBKNMorphism.Algebra.LieAlgebras.ReductiveComplexGroup
import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieAlgebras
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- Pass from the angular covering of a connected group to ordinary open
coordinates of the torus. The logarithm for the inverse germ is taken
at the ratio to the specified lift, so its argument is near one. -/
theorem torusCentralQuotient (G S : ComplexManifold.{0})
    [Group G.carrier] [Group S.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier]
    [ConnectedSpace G.carrier] [ConnectedSpace S.carrier]
    [IsTopologicalGroup G.carrier] [IsTopologicalGroup S.carrier]
    (r : ℕ) (q : (Fin r → ℂˣ) × S.carrier →* G.carrier)
    (hf : (q.ker : Set ((Fin r → ℂˣ) × S.carrier)).Finite) (hz : q.ker ≤ Subgroup.center _)
    (h : Reductive.HolomorphicCover G S r (connectedComponent (1:G.carrier))
      (fun z => q (Reductive.expPoint z))) :
    FiniteCentralQuotient G.model S.model q := by
  let U : Vec r × S.carrier → Torus r × S.carrier :=
    fun y => Reductive.expPoint ((fun i => Complex.log (y.1 i)),y.2)
  let Q : Vec r × S.carrier → G.carrier := fun y => q (U y)
  have hq (a : Torus r × S.carrier) : Q (asPoint a) = q a :=
    congrArg q (Reductive.exp_logPoint a)
  have he : Differentiable ℂ (fun v : Vec r => torusVec (Reductive.expVector v)) := by
    intro v
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin r => ℂ) i v).cexp
  have hl (a : Torus r × S.carrier) :
      ∃ L : Vec r × S.carrier → Vec r × S.carrier,
        L (asPoint a) = Reductive.logPoint a ∧
        MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,S.model)))
          ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,S.model))) L (asPoint a) ∧
        (∀ᶠ y in 𝓝 (asPoint a), asPoint (Reductive.expPoint (L y)) = y) := by
    let l : Vec r → Vec r := fun z i =>
      Complex.log (a.1 i).val + Complex.log (z i / (a.1 i).val)
    have h₀ : l (torusVec a.1) = (Reductive.logPoint a).1 := by
      funext i
      change Complex.log (a.1 i).val +
        Complex.log ((a.1 i).val / (a.1 i).val) = Complex.log (a.1 i).val
      rw [div_self (a.1 i).ne_zero,Complex.log_one,add_zero]
    have hd : DifferentiableAt ℂ l (torusVec a.1) := by
      apply differentiableAt_pi.mpr
      intro i
      have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z / (a.1 i).val))
          (a.1 i).val := by
        apply (differentiableAt_id.div_const (a.1 i).val).clog
        change (a.1 i).val / (a.1 i).val ∈ Complex.slitPlane
        rw [div_self (a.1 i).ne_zero]
        exact Complex.one_mem_slitPlane
      have hm := DifferentiableAt.comp (f := fun v : Vec r => v i)
        (g := fun z : ℂ => Complex.log (z / (a.1 i).val)) (torusVec a.1)
        hd (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin r => ℂ) i (torusVec a.1))
      exact (differentiableAt_const _).add hm
    refine ⟨fun y => (l y.1,y.2),Prod.ext h₀ rfl,?_,?_⟩
    · have hfst : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,S.model)))
          𝓘(ℂ,Vec r) (@Prod.fst (Vec r) S.carrier) (asPoint a) := mdifferentiableAt_fst
      exact (hd.mdifferentiableAt.comp (asPoint a) hfst).prodMk mdifferentiableAt_snd
    · have hn : ∀ᶠ y in 𝓝 (asPoint a), ∀ i, y.1 i ≠ 0 := by
        apply Filter.eventually_all.mpr
        intro i
        exact ((continuous_apply i).comp continuous_fst).continuousAt.eventually_ne
          (a.1 i).ne_zero
      filter_upwards [hn] with y hy
      refine Prod.ext ?_ rfl
      funext i
      change Complex.exp (Complex.log (a.1 i).val +
        Complex.log (y.1 i / (a.1 i).val)) = y.1 i
      rw [Complex.exp_add,Complex.exp_log (a.1 i).ne_zero,
        Complex.exp_log (div_ne_zero (hy i) (a.1 i).ne_zero),
        mul_div_cancel₀ _ (a.1 i).ne_zero]
  refine ⟨?_,hf.to_subtype,?_,Q,hq,?_,?_⟩
  · intro g
    have hg : g ∈ connectedComponent (1 : G.carrier) :=
      isPreconnected_univ.subset_connectedComponent (mem_univ _) (mem_univ _)
    rw [← h.1] at hg
    obtain ⟨z,hz'⟩ := hg
    exact ⟨Reductive.expPoint z,hz'⟩
  · intro k hk x
    exact (Subgroup.mem_center_iff.mp (hz (show k ∈ q.ker from hk)) x).symm
  · intro a
    obtain ⟨L,_,hd,hs⟩ := hl a
    apply ((h.2.1.mdifferentiable (by simp)) (L (asPoint a)) |>.comp
      (asPoint a) hd).congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    exact (congrArg Q hy.symm).trans (hq (Reductive.expPoint (L y)))
  · intro a
    obtain ⟨L,h₀,hd,hs⟩ := hl a
    obtain ⟨b,hb,hleft,hright⟩ := h.2.2 (Reductive.logPoint a)
    dsimp only at hb hleft hright
    rw [Reductive.exp_logPoint] at hb hright
    have hb' := hb.mdifferentiableAt (by simp)
    refine ⟨fun g => Reductive.expPoint (b g),?_,?_,hb'.snd,hright,?_⟩
    · have hba := hleft.self_of_nhds
      rw [Reductive.exp_logPoint] at hba
      exact (congrArg Reductive.expPoint hba).trans (Reductive.exp_logPoint a)
    · exact (he (b (q a)).1).mdifferentiableAt.comp (q a) hb'.fst
    · have ht : Tendsto L (𝓝 (asPoint a)) (𝓝 (Reductive.logPoint a)) :=
        h₀ ▸ hd.continuousAt.tendsto
      filter_upwards [ht.eventually hleft,hs] with y hy heq
      have hQ : Q y = q (Reductive.expPoint (L y)) := by
        exact (congrArg Q heq.symm).trans (hq _)
      rw [hQ,hy]
      exact heq

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
