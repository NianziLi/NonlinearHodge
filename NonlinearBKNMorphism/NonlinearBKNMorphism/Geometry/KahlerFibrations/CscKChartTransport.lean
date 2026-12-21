import NonlinearBKNMorphism.Geometry.KahlerFibrations.TimeDependentPolarizedLift
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothTimeFlow
import NonlinearBKNMorphism.Geometry.KahlerFibrations.IsotopyPullback
import NonlinearBKNMorphism.Geometry.KahlerFibrations.IsotopyParameters
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedKillingPotentials

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  [CompactSpace Y] [T2Space Y] {ι : Type*} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Polarized transport on a Euclidean parameter domain, starting from
the potentials and the two infinitesimal identities for the forms. -/
theorem chartTransport_of_potential {H : LineAtlas n Y ι} {U : Set E} {D : Set (E × ℝ)}
    {η : E → ℝ → Forms n Y} {V : E → ℝ → Patch n Y → Coord n → Coord n}
    {p u : E → ℝ → Y → ℝ} (hV : SmoothHolomorphicField U D V)
    (hη : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom))
    (ho : ∀ b t, (b,t) ∈ D → Kahler (η b t))
    (hH : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, InChernClass H (η b t))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom))
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => u q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom))
    (he : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
      η b t c x v w = η b 0 c x v w + 2 * (ddc (p b t) c x v w - ddc (p b 0) c x v w))
    (hd : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (u b t ∘ c.param) x v = η b t c x (Complex.I • V b t c x) v)
    (ht : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
      HasDerivAt (fun s => η b s c x v w) (2 * ddc (u b t) c x v w) t)
    (hw : ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
      HasDerivAt (fun s => η b s c x v w)
        (-exteriorOne (fun z => η b t c z (V b t c z)) x v w) t) :
    ∃ a, ChartTransport H U η V a := by
  obtain ⟨a,ha⟩ := smoothTimeFlow hV
  refine ⟨a, ⟨D,hV⟩, ha, ?_⟩
  intro b hb
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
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
  refine ⟨ha.pullback hV η hη ho hw b hb,
    timeDependent_polarized_lift hb hV ha (ho b 0 (hV.sub ⟨hb,h0⟩))
      (hH b hb 0 h0) (slice p hp) (slice u hu) (he b hb) (hd b hb), ?_, u b, ?_⟩
  · intro t ht'
    exact PolarizedKilling.imaginary_infinitesimal (ho b t (hV.sub ⟨hb,ht'⟩)) (hH b hb t ht')
      (V b t) (hV.law b hb t ht') (hV.hol b hb t ht') (u b t) (us t ht') (hd b hb t ht')
  · intro t ht'
    exact ⟨us t ht', hd b hb t ht',
      fun c x hx v w => (ht b hb t ht' c x hx v w).hasDerivWithinAt⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
