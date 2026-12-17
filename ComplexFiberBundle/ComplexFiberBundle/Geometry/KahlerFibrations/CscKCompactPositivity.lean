import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeCharts
import Mathlib

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- The strict positivity condition is open among real bilinear forms.
The unit sphere is compact, including the empty sphere in dimension zero. -/
theorem eventually_positive {A : Bilinear n}
    (ha : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)) :
    ∀ᶠ B in 𝓝 A, ∀ v : Coord n, v ≠ 0 → 0 < B v (Complex.I • v) := by
  have h : ∀ᶠ B in 𝓝 A, ∀ v ∈ sphere (0 : Coord n) 1, 0 < B v (Complex.I • v) := by
    apply (isCompact_sphere (0 : Coord n) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by intro he; simp [he] at hv
    have hc : Continuous (fun p : Bilinear n × Coord n => p.1 p.2 (Complex.I • p.2)) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply (continuous_snd.const_smul Complex.I)
    exact hc.continuousAt.eventually (lt_mem_nhds (ha v hn))
  filter_upwards [h] with B hb v hv
  have hpos := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : Coord n) 1 := by
    rw [mem_sphere,dist_zero_right]
    simp only [u,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hpos.ne']
  have hv' : v = ‖v‖ • u := (smul_inv_smul₀ hpos.ne' v).symm
  calc
    0 < ‖v‖ * (‖v‖ * B u (Complex.I • u)) :=
      mul_pos hpos (mul_pos hpos (hb u hu))
    _ = B v (Complex.I • v) := by
      conv_rhs => rw [hv']
      rw [smul_comm Complex.I ‖v‖,map_smul B ‖v‖,smul_apply,map_smul (B u) ‖v‖,
        smul_eq_mul,smul_eq_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y]

/-- Shrink around an arbitrary parameter subset on which the forms
are Kähler. Compactness of the fiber gives one parameter neighborhood
for positivity at all of its points. No compactness of the base is used. -/
theorem shrink_positive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D S : Set (E × ℝ)} (hd : IsOpen D) (hi : S ⊆ D)
    {ρ : E → ℝ → Forms n Y}
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => ρ q.1.1 q.1.2 c q.2) (D ×ˢ c.dom))
    (htr : ∀ b t, (b,t) ∈ D → ∀ (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n),
      x ∈ c.dom → g x ∈ d.dom → DifferentiableAt ℂ g x →
      (∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) →
      ∀ v w, ρ b t c x v w = ρ b t d (g x) (fderiv ℝ g x v) (fderiv ℝ g x w))
    (ho : ∀ b t, (b,t) ∈ S → Kahler (ρ b t)) :
    ∃ D' : Set (E × ℝ), IsOpen D' ∧ S ⊆ D' ∧ D' ⊆ D ∧
      ∀ b t, (b,t) ∈ D' → ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v : Coord n, v ≠ 0 →
        0 < ρ b t c x v (Complex.I • v) := by
  let P := fun (p : E × ℝ) (y : Y) => ∀ c : Patch n Y, ∀ x ∈ c.dom, c.param x = y →
    ∀ v : Coord n, v ≠ 0 → 0 < ρ p.1 p.2 c x v (Complex.I • v)
  let good := {p : E × ℝ | p ∈ D ∧ ∀ y ∈ (univ : Set Y), P p y}
  refine ⟨interior good,isOpen_interior,?_,fun _ hp => (interior_subset hp).1,?_⟩
  · intro p hp
    have hA := ho p.1 p.2 hp
    apply mem_interior_iff_mem_nhds.mpr
    have h : ∀ᶠ q in 𝓝 p, ∀ y ∈ (univ : Set Y), P q y := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro y _
      obtain ⟨d,_,hy⟩ := smoothPatchCover (n := n) y
      obtain ⟨hz,_,hr⟩ := readSpec d hy
      have hread : ContinuousAt (fun q : (E × ℝ) × Y => reader d q.2) (p,y) :=
        (hr.continuousAt.comp (f := Prod.snd) (x := (p,y)) continuousAt_snd)
      have hρ : ContinuousAt (fun q : (E × ℝ) × Coord n => ρ q.1.1 q.1.2 d q.2)
          (p,reader d y) :=
        (hs d).continuousOn.continuousAt ((hd.prod d.openDom).mem_nhds ⟨hi hp,hz⟩)
      have hc : ContinuousAt (fun q : (E × ℝ) × Y => ρ q.1.1 q.1.2 d (reader d q.2)) (p,y) :=
        hρ.comp (g := fun q : (E × ℝ) × Coord n => ρ q.1.1 q.1.2 d q.2) (f := fun q : (E × ℝ) × Y => (q.1,reader d q.2))
          (continuousAt_fst.prodMk hread)
      have he := hc.eventually (eventually_positive ((hA.1 d).2.2 _ hz).2.2.1)
      filter_upwards [he,continuousAt_fst.eventually (hd.eventually_mem (hi hp)),
        continuousAt_snd.eventually (d.openImage.eventually_mem hy)]
        with q hq hD hy' c x hx hx' v hv
      have hy'' : c.param x ∈ chartSet d := hx'.symm ▸ hy'
      obtain ⟨hz',hg,heq⟩ := transition_data c d hx hy''
      let g := changeParam c d
      have hv' : fderiv ℝ g x v ≠ 0 := by
        intro hzero
        have hpos := ((hA.1 c).2.2 _ hx).2.2.1 v hv
        rw [hA.2 c d x g hx hz' hg heq,hzero,map_zero] at hpos
        exact lt_irrefl 0 hpos
      rw [htr _ _ hD c d x g hx hz' hg heq]
      have hc' : fderiv ℝ g x (Complex.I • v) = Complex.I • fderiv ℝ g x v := by
        rw [hg.fderiv_restrictScalars ℝ]
        exact map_smul (fderiv ℂ g x) Complex.I v
      rw [hc']
      have hxy : g x = reader d q.2 := congrArg (reader d) hx'
      rw [hxy]
      exact hq _ hv'
    exact (hd.eventually_mem (hi hp)).and h
  · intro b t hp c x hx v hv
    exact (interior_subset hp).2 (c.param x) (mem_univ _) c x hx rfl v hv

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
