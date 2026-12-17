import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseActionFlow

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

/-- An Albanese map in translation coordinates. The pullbacks of
translation-invariant covectors are exactly the holomorphic one-forms.
Only this feature of its construction from periods is used below. -/
structure AlbaneseMap (n : ℕ) (Y V T : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T] where
  val : Y → T
  continuous : Continuous val
  coord : T → OpenPartialHomeomorph T V
  mem : ∀ t, t ∈ (coord t).source
  d : Patch n Y → Coord n → Coord n →L[ℂ] V
  deriv : ∀ (t : T) (c : Patch n Y) (z : Coord n), z ∈ c.dom →
    val (c.param z) ∈ (coord t).source →
    HasFDerivAt ((coord t ∘ val) ∘ c.param) (d c z) z
  hol : ∀ ℓ : StrongDual ℂ V, HolomorphicOne (fun c z => ℓ.comp (d c z))
  universal : ∀ α, HolomorphicOne α → ∃ ℓ : StrongDual ℂ V,
    ∀ c z, z ∈ c.dom → α c z = ℓ.comp (d c z)

namespace AlbaneseMap

variable (a : AlbaneseMap n Y V T)

theorem d_iff (X : Patch n Y → Coord n → Coord n) :
    (∀ c z, z ∈ c.dom → a.d c z (X c z) = 0) ↔ KillsOneForms X := by
  constructor
  · intro h α hα c z hz
    obtain ⟨ℓ,hℓ⟩ := a.universal _ hα
    rw [hℓ c z hz,ContinuousLinearMap.comp_apply,h c z hz,map_zero]
  · intro h c z hz
    by_contra hn
    obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hn)
    have hv : ℓ (a.d c z (X c z)) = 0 := h _ (a.hol ℓ) c z hz
    rw [hv] at hℓ
    exact (norm_ne_zero_iff.mpr hn) (by simpa using hℓ.symm)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Equality of the Albanese map along entire orbits is equivalent to
vanishing on the generating field. -/
theorem flow_iff (F : HolFlow n Y) :
    (∀ s y, a.val ((F.φ s).e y) = a.val y) ↔ KillsOneForms F.W := by
  rw [← a.d_iff]
  have hd (s : ℝ) (y : Y) (t : T) (c : Patch n Y) (x : Coord n)
      (hx : x ∈ c.dom) (hy : c.param x = (F.φ s).e y)
      (ht : a.val (c.param x) ∈ (a.coord t).source) :
      HasDerivAt (fun r => a.coord t (a.val ((F.φ r).e y))) (a.d c x (F.W c x)) s := by
    have h := (a.deriv t c x hx ht).restrictScalars ℝ
    have p := F.chart_deriv c s y hx hy (g := a.coord t ∘ a.val) h.differentiableAt
    rw [h.fderiv] at p
    exact p
  constructor
  · intro h c z hz
    let y := c.param z
    have p := hd 0 y (a.val y) c z hz (F.zero y).symm (a.mem _)
    simp only [h] at p
    exact p.unique (hasDerivAt_const _ _)
  · intro h s y
    let f := fun r => a.val ((F.φ r).e y)
    have hf : Continuous f := a.continuous.comp (F.continuous_curve y)
    have hloc : IsLocallyConstant f := by
      apply (IsLocallyConstant.iff_eventually_eq f).mpr
      intro u
      let e := a.coord (f u)
      let U := f ⁻¹' e.source
      let g := fun r => e (f r)
      have hu : u ∈ U := a.mem _
      have hu' : IsOpen U := e.open_source.preimage hf
      have hv (r : ℝ) (hr : r ∈ U) : HasDerivAt g 0 r := by
        obtain ⟨c,x,hx,hy⟩ := patchCover (n := n) ((F.φ r).e y)
        have p := hd r y (f u) c x hx hy (by rw [hy]; exact hr)
        rw [h c x hx] at p
        exact p
      have hdg : DifferentiableOn ℝ g U :=
        fun r hr => (hv r hr).differentiableAt.differentiableWithinAt
      have hz : EqOn (_root_.deriv g) 0 U := fun r hr => (hv r hr).deriv
      have hn := hu'.isOpen_inter_preimage_of_deriv_eq_zero hdg hz {g u}
      filter_upwards [hn.mem_nhds (show u ∈ U ∩ g ⁻¹' {g u} from ⟨hu,rfl⟩)] with r hr
      exact e.injOn hr.1 hu hr.2
    exact (hloc.apply_eq_of_preconnectedSpace s 0).trans (congrArg a.val (F.zero y))

/-- The identity component of the subgroup acting trivially on the
Albanese map, computed in the compact-open topology on automorphisms. -/
def InKernel (f : Bihol n Y) : Prop :=
  ∃ S : Set C(Y,Y), IsPreconnected S ∧
    S ⊆ {u | (∃ g : Bihol n Y, underlyingMap g = u) ∧ ∀ y, a.val (u y) = a.val y} ∧
    ContinuousMap.id Y ∈ S ∧ underlyingMap f ∈ S

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem preserves {f : Bihol n Y} (h : a.InKernel f) (y : Y) : a.val (f.e y) = a.val y := by
  obtain ⟨S,_,hs,_,hf⟩ := h
  exact (hs hf).2 y

theorem flow_inKernel (F : HolFlow n Y) (h : KillsOneForms F.W) (t : ℝ) :
    a.InKernel (F.φ t) := by
  let g := fun r => underlyingMap (F.φ r)
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ F.continuous
  refine ⟨range g,isPreconnected_range hg,?_,⟨0,ContinuousMap.ext (F.zero)⟩,mem_range_self t⟩
  rintro _ ⟨r,rfl⟩
  exact ⟨⟨F.φ r,rfl⟩,(a.flow_iff F).mpr h r⟩

end AlbaneseMap

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

/-- The only condition placing the closed action inside the automorphism
group is an equality of images at the level of points. -/
def PresentsKernel (a : AlbaneseMap n Y V T) (A : Action n Y (complexFrame G)) : Prop :=
  ∀ f : Bihol n Y, a.InKernel f ↔ ∃ g, A.act g = f

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
