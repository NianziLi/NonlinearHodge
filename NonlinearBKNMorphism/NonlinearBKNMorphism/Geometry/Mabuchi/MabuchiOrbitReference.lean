import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiStripComparison
import NonlinearBKNMorphism.Geometry.Mabuchi.InducedOrbitGeodesics

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

namespace ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Realize the preferred chart as one of the holomorphic patches used
for the orbit action. Its inverse is extended measurably off the target
as in KahlerMeasure.covered. -/
def preferred (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (y : Y) : Patch n Y := by
  classical
  let e := chartAt (Coord n) y
  let p : Coord n → Y := fun z => if z ∈ e.target then e.symm z else y
  have hp (z : Coord n) (hz : z ∈ e.target) : p z = e.symm z := ite_eq_left hz
  have hi : p '' e.target = e.source := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hp z hz]
      exact e.symm.map_source hz
    · intro hw
      exact ⟨e w,e.map_source hw,(hp _ (e.map_source hw)).trans (e.left_inv hw)⟩
  have hm : Measurable p := by
    apply measurable_of_isOpen
    intro s hs
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' s) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        (e.symm.continuousAt hz.1 (hs.mem_nhds hz.2))
    have hset : p ⁻¹' s = (e.target ∩ e.symm ⁻¹' s) ∪
        (e.targetᶜ ∩ (fun _ : Coord n => y) ⁻¹' s) := by
      ext z
      by_cases hz : z ∈ e.target <;> simp [p,hz]
    rw [hset]
    exact ho.measurableSet.union
      (e.open_target.measurableSet.compl.inter (measurable_const hs.measurableSet))
  let c : Patch n Y :=
    { dom := e.target
      param := p
      openDom := e.open_target
      openImage := by rw [hi]; exact e.open_source
      meas := hm.comp (show Measurable (@complexify n) from (realFrame n).continuous.measurable)
      hol := by
        intro z hz
        have hd : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e.symm z := by
          have hs : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e.symm e.target := by
            apply contMDiffOn_chart_symm
          exact (hs.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [e.open_target.mem_nhds hz] with w hw
        exact hp w hw
      inverse := by
        refine ⟨e,?_⟩
        intro z hz
        rw [hp z hz]
        refine ⟨e.right_inv hz,?_⟩
        have hs : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e e.source := by
          apply contMDiffOn_chart
        exact (hs.contMDiffAt (e.open_source.mem_nhds (e.symm.map_source hz))).mdifferentiableAt
          (by simp) }
  exact c

lemma preferred_param (p : Y) {z : Coord n} (hz : z ∈ (chrt n p).target) :
    (preferred n p).param z = (chrt n p).symm z := by
  classical
  exact ite_eq_left hz

lemma preferred_image (p : Y) : p ∈ (preferred n p).param '' (preferred n p).dom := by
  have hp := mem_chart_source (Coord n) p
  have hz := (chrt n p).map_source hp
  exact ⟨_,hz,(preferred_param p hz).trans ((chrt n p).left_inv hp)⟩

/-- No additional reference form is chosen. Its coefficient in each
preferred chart is that of the given form on that same chart. -/
def orbitReference {Ω : Forms n Y} (hΩ : Kahler Ω) : KahlerReference n Y where
  coeff p := Ω (preferred n p)
  smooth p := (hΩ.1 (preferred n p)).1
  skew p z hz x y := by
    have halt := ((hΩ.1 (preferred n p)).2.2 z hz).1
    have he := halt (x + y)
    simp only [map_add,add_apply,halt,zero_add,add_zero] at he
    exact eq_neg_of_add_eq_zero_right he
  invariant p z hz := ((hΩ.1 (preferred n p)).2.2 z hz).2.1
  positive p z hz := ((hΩ.1 (preferred n p)).2.2 z hz).2.2.1
  closed p z hz := ((hΩ.1 (preferred n p)).2.2 z hz).2.2.2
  overlap p q z hz hq := by
    let e := chrt n p
    let f := chrt n q
    have he : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) e.symm z :=
      ((show ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ e.symm e.target from contMDiffOn_chart_symm).contMDiffAt
        (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have hf : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) f (e.symm z) :=
      ((show ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ f f.source from contMDiffOn_chart).contMDiffAt
        (f.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℂ (f ∘ e.symm) z := by
      apply (hf.comp z he).2.differentiableAt
      simp
    apply hΩ.2 (preferred n p) (preferred n q) z (f ∘ e.symm) hz (f.map_source hq) hd
    filter_upwards [e.open_target.mem_nhds hz,he.continuousAt (f.open_source.mem_nhds hq)]
      with w hw h
    exact (preferred_param p hw).trans
      ((preferred_param q (f.map_source h)).trans (f.left_inv h)).symm

/-- Equality of preferred chart coefficients detects equality of the
actual forms, including the specified zero extensions off patch domains. -/
theorem preferred_separates
    {Ω Ψ : Forms n Y} (hΩ : Kahler Ω) (hΨ : Kahler Ψ)
    (he : ∀ p z, z ∈ (chrt n p).target →
      Ω (preferred n p) z = Ψ (preferred n p) z) : Ω = Ψ := by
  funext c z
  by_cases hz : z ∈ c.dom
  · let p := c.param z
    let b := preferred n p
    have hm : c.param z ∈ b.param '' b.dom := preferred_image p
    obtain ⟨h1,h2,h3⟩ := transition c b z hz hm
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [hΩ.2 c b z _ hz h1 h2 h3,hΨ.2 c b z _ hz h1 h2 h3]
    have hb : Ω b ((recover b ∘ c.param) z) = Ψ b ((recover b ∘ c.param) z) := he p _ h1
    rw [hb]
  · rw [(hΩ.1 c).2.1 _ hz,(hΨ.1 c).2.1 _ hz]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} [CompactSpace Y] [T2Space Y]
    (A : HolAction P n Y) {Ω : Forms n Y}

lemma orbit_kahler (hΩ : Kahler Ω) (q : G ⧸ A.stabilizer Ω) :
    Kahler (formOrbit A Ω q) := by
  let f := A.back (rep q)
  refine ⟨fun c => hΩ.1 (move f c),?_⟩
  intro c d z g hz hg hd he a b
  exact hΩ.2 (move f c) (move f d) z g hz hg hd
    (he.mono fun _ hw => congrArg (fun y => f.e y) hw) a b

/-- The smooth coefficients determine an actual coset. This uses the
stabilizer of the given form and the inverse pullback action. -/
theorem coset_eq_of_preferred (hΩ : Kahler Ω) {p q : G ⧸ A.stabilizer Ω}
    (he : ∀ y z, z ∈ (chrt n y).target →
      formOrbit A Ω p (preferred n y) z = formOrbit A Ω q (preferred n y) z) : p = q := by
  have he' : A.orbit Ω (rep p) = A.orbit Ω (rep q) :=
    preferred_separates (orbit_kahler A hΩ p) (orbit_kahler A hΩ q) he
  apply (project_rep p).symm.trans
  apply Eq.trans _ (project_rep q)
  apply (project_eq _ _ _).mpr
  change A.orbit Ω ((rep p)⁻¹ * rep q) = Ω
  rw [A.orbit_mul,← he',← A.orbit_mul,inv_mul_cancel,A.orbit_one]

end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
