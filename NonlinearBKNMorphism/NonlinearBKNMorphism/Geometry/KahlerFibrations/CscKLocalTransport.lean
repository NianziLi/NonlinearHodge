import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKGradientVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKHolomorphicVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKChartTransport
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothPolarizedPotentials

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable [BorelSpace Y] {ι : Type*} {H : LineAtlas n Y ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {η ρ : E → ℝ → Forms n Y}

theorem ChartTransport.congr {V : E → ℝ → Patch n Y → Coord n → Coord n}
    {a : E → ℝ → Bihol n Y} (h : ChartTransport H U ρ V a)
    (he : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ρ b t = η b t) :
    ChartTransport H U η V a := by
  refine ⟨h.field,h.flow,?_⟩
  intro b hb
  have hρ := h.eqns b hb
  refine ⟨?_,hρ.lift,?_,?_⟩
  · intro t ht
    rw [← he b hb t ht,← he b hb 0 (left_mem_Icc.mpr zero_le_one)]
    exact hρ.pullback t ht
  · intro t ht
    rw [← he b hb t ht]
    exact hρ.imag t ht
  · obtain ⟨u,hu⟩ := hρ.potential
    refine ⟨u,?_⟩
    intro t ht
    obtain ⟨hs,hg,hd⟩ := hu t ht
    refine ⟨hs,?_,?_⟩
    · rw [← he b hb t ht]
      exact hg
    · intro c x hx v w
      exact (hd c x hx v w).congr (fun s hs' => by rw [he b hb s hs'])
        (by rw [he b hb t ht])

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    [FiniteDimensional ℝ E]

/-- Local transport for an ambient family of Kähler forms. The
polarization and cscK conditions are imposed only on the closed interval. -/
theorem local_transport {D : Set (E × ℝ)} (hU : IsOpen U)
    (hd : IsOpen D) (hi : U ×ˢ Icc (0:ℝ) 1 ⊆ D)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom))
    (ho : ∀ b t, (b,t) ∈ D → Kahler (η b t))
    (hH : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, InChernClass H (η b t))
    (hc : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∃ S : ℝ,
      ∀ c, ∀ x ∈ c.dom, scalar (η b t c) x = S) :
    ∃ V a, ChartTransport H U η V a := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hp' : ∃ (p : E → ℝ → Y → ℝ) (Ω : Forms n Y),
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom)) ∧
      ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
        η b t c x v w = Ω c x v w + 2 * ddc (p b t) c x v w := by
    rcases U.eq_empty_or_nonempty with h|⟨b,hb⟩
    · exact ⟨fun _ _ _ => 0,fun _ _ => 0,fun _ => contDiffOn_const,
        fun _ hz => False.elim (by simp [h] at hz)⟩
    · obtain ⟨p,_,hp,he⟩ := extend_polarized_potentials hd hi (ho b 0 (hi ⟨hb,h0⟩))
        (hH b hb 0 h0) (fun b t h => ho b t (hi h))
        (fun b t h => hH b h.1 t h.2) hs
      exact ⟨p,η b 0,hp,fun a ha t ht => he a t ⟨ha,ht⟩⟩
  obtain ⟨p,Ω,hp,he⟩ := hp'
  let u := potentialTime p
  have hu := potentialTime_contDiff hd (p := p) hp
  obtain ⟨W,hl,hw,hg,hder⟩ := gradient_variation hd hi ho hs (p := p) hp (Ω := Ω) he
  let V := fun b t c x => -W b t c x
  have hV : SmoothHolomorphicField U D V := by
    refine ⟨hU,hd,hi,?_,fun c => (hw c).neg,?_⟩
    · intro b hb t ht c d x g hx hy hg' he'
      unfold V
      rw [map_neg,hl b t (hi ⟨hb,ht⟩) c d x g hx hy hg' he']
    · intro b hb t ht c
      have ht' : (b,t) ∈ D := hi ⟨hb,ht⟩
      have hσ (d : Patch n Y) (x) (hx : x ∈ d.dom) :
          ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => η b q.1 d q.2) (t,x) :=
        ((hs d).contDiffAt ((hd.prod d.openDom).mem_nhds ⟨ht',hx⟩)).comp
          (f := fun q : ℝ × Coord n => ((b,q.1),q.2)) (t,x)
          ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
      have hW (d : Patch n Y) : ContDiffOn ℝ ∞ (W b t d) d.dom := by
        intro x hx
        exact (((hw d).contDiffAt ((hd.prod d.openDom).mem_nhds ⟨ht',hx⟩)).comp
          (f := fun q => ((b,t),q)) x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
      have hφ (d : Patch n Y) : ContDiffOn ℝ ∞ (u b t ∘ d.param) d.dom := by
        intro x hx
        exact (((hu d).contDiffAt ((hd.prod d.openDom).mem_nhds ⟨ht',hx⟩)).comp
          (f := fun q => ((b,t),q)) x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
      exact (holomorphic_variation (η := η b) (u := u b t) ht (ho b t ht') hσ
        (hc b hb) (hl b t ht') hW hφ (hg b t ht')
        (fun d x hx v w => (hder b hb t ht d x hx v w).2.1) c).neg
  refine ⟨V,chartTransport_of_potential (p := p) (u := u) hV hs ho hH hp hu ?_ ?_
    (fun b hb t ht c x hx v w => (hder b hb t ht c x hx v w).1)
    (fun b hb t ht c x hx v w => (hder b hb t ht c x hx v w).2.2)⟩
  · intro b hb t ht c x hx v w
    rw [he b hb t ht c x hx,he b hb 0 h0 c x hx]
    ring
  · intro b hb t ht c x hx v
    have ht' := hi (show (b,t) ∈ U ×ˢ Icc (0:ℝ) 1 from ⟨hb,ht⟩)
    have hj := (((ho b t ht').1 c).2.2 x hx).2.1 (W b t c x) (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,hg b t ht' c x hx] at hj
    unfold V
    rw [smul_neg,map_neg,neg_apply]
    exact hj.symm

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
