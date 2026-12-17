import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseIsotopy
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

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable [BorelSpace Y] 
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {η ρ : E → ℝ → Forms n Y}

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [FiniteDimensional ℝ E] {R T : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
  [TopologicalSpace T] {a : AlbaneseMap n Y R T}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

/-- Transport along a smooth path through cscK potentials. Both endpoints
are included, and the automorphisms actually belong to the identity
component of the Albanese kernel. -/
theorem albaneseTransport (B : KernelGroup a G) {D : Set (E × ℝ)} (hU : IsOpen U)
    (hd : IsOpen D) (hi : U ×ˢ Icc (0:ℝ) 1 ⊆ D)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom))
    (ho : ∀ b t, (b,t) ∈ D → Kahler (η b t))

    (p : E → ℝ → Y → ℝ) (Ω : Forms n Y)
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom))
    (he : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      η b t c x v w = Ω c x v w + 2 * ddc (p b t) c x v w)
    (hc : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∃ S : ℝ,
      ∀ c, ∀ x ∈ c.dom, scalar (η b t c) x = S) :

    ∃ W F, SmoothIsotopy U W F ∧ ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1,
      pull (F b t) (η b t) = η b 0 ∧ ∃ g, B.act g = F b t := by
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

  have dh : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (u b t ∘ c.param) x v = η b t c x (Complex.I • V b t c x) v := by
    intro b hb t ht c x hx v
    have ht' := hi (show (b,t) ∈ U ×ˢ Icc (0:ℝ) 1 from ⟨hb,ht⟩)
    have hj := (((ho b t ht').1 c).2.2 x hx).2.1 (W b t c x) (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,hg b t ht' c x hx] at hj
    unfold V
    rw [smul_neg,map_neg,neg_apply]
    exact hj.symm

  obtain ⟨F,hF⟩ := smoothTimeFlow hV
  refine ⟨V,F,hF,?_⟩
  intro b hb t ht
  refine ⟨hF.pullback hV η hs ho
    (fun b hb t ht c x hx v w => (hder b hb t ht c x hx v w).2.2) b hb t ht,?_⟩
  apply (B.image _).mp
  apply a.isotopy hF hb _ t ht
  have slice (g : E → ℝ → Y → ℝ)
      (hg : ∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => g q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom))
      (t) (ht' : t ∈ Icc (0:ℝ) 1) (c : Patch n Y) x (hx : x ∈ c.dom) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord n => g b z.1 (c.param z.2)) (t,x) := by
    have hm : ((b,t),x) ∈ D ×ˢ c.dom := ⟨hV.sub ⟨hb,ht'⟩,hx⟩
    exact ((hg c).contDiffAt ((hV.openD.prod c.openDom).mem_nhds hm)).comp
      (f := fun z : ℝ × Coord n => ((b,z.1),z.2)) (t,x)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  have us (t) (ht' : t ∈ Icc (0:ℝ) 1) : SmoothPotential (n := n) (u b t) := by
    apply (smoothPotential_iff_chartwise _).mpr
    intro c x hx
    exact ((slice u hu t ht' c x hx).comp (f := fun z => (t,z)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

  intro s hs'
  obtain ⟨X,hX,_⟩ := field_of_patches (V b s) (hV.law b hb s hs') (hV.hol b hb s hs')
  have hX' : Hamiltonian (η b s) (Complex.I • X) := by
    refine ⟨u b s,us s hs',?_⟩
    intro c x hx
    rw [patch_csmul,hX c x hx]
    exact ContinuousLinearMap.ext (dh b hb s hs' c x hx)
  have hk := vanishing_of_hamiltonian (ho b s (hi ⟨hb,hs'⟩)) hX'
  intro α hα c z hz
  have h := hk α hα c z hz
  rw [patch_csmul,hX c z hz,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
