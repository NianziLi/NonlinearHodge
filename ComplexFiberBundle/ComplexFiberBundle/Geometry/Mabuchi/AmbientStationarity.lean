import ComplexFiberBundle.Geometry.Mabuchi.SmoothPotentialFamilies
import ComplexFiberBundle.Geometry.Mabuchi.SmoothOrbitPotentials
import ComplexFiberBundle.Geometry.Mabuchi.SmoothVariationData

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]


variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
  {η Ω : Forms n Y} {u v w : Y → ℝ}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}
    {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

variable {C : SheetCover B Γ U}
open Equivariant


/-- Plots of forms in the fixed Kähler class. Smoothness is tested
on the actual coefficients. Membership imposes no dependence of the
pointwise potential on the parameter. -/
def FormPlot {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Forms n Y) (F : X → Forms n Y) (x : X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    (∀ w ∈ W, PotentialClass Ω (F w)) ∧
    ∀ (c : Patch n Y) a b, ContDiffOn ℝ ∞
      (fun p : X × Coord n => F p.1 c p.2 a b) (W ×ˢ c.dom)

theorem formPlot_iff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X → Forms n Y} {x : X} (h : Kahler Ω) :
    FormPlot Ω F x ↔ PotentialPlot Ω F x := by
  constructor
  · rintro ⟨W,ho,hx,hm,hf⟩
    obtain ⟨φ,_,hs,he⟩ := LocalPoisson.smooth_potential_families
      (Classical.arbitrary Y) ho h hm hf
    exact ⟨W,φ,ho,hx,fun w hw => (hm w hw).2.1,hs,he⟩
  · intro hp
    obtain ⟨W,D,hx,hs⟩ := PotentialPlot.chart h hp
    exact ⟨W,hs.openSet,hx,hs.member,fun c _ _ =>
      ((hs.forms c).clm_apply contDiffOn_const).clm_apply contDiffOn_const⟩

def SmoothFormVariation (C : SheetCover B Γ U) (Ω : Forms n Y)
    (H : ℝ → U → Forms n Y) : Prop :=
  ∀ i z, z ∈ (B.c i).target → FormPlot Ω (sheetPlot C H i) (0,z)

theorem smoothFormVariation_iff (h : Kahler Ω) {H : ℝ → U → Forms n Y} :
    SmoothFormVariation C Ω H ↔ SmoothPotentialVariation C Ω H :=
  ⟨fun hp i z hz => (formPlot_iff h).mp (hp i z hz),
   fun hp i z hz => (formPlot_iff h).mpr (hp i z hz)⟩

open KillingAtOrigin KillingVariation
variable {K : Subgroup G}

variable [T2Space S] [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]


omit [T2Space S] in
/-- Every smooth quotient variation gives a smooth potential variation.
The representatives are global on Y and may leave the chosen orbit chart
as the lifted base point varies. There is one choice for every sheet. -/
theorem orbit_smooth_variation (h : Kahler Ω) (M : MomentMap A Ω)
    (R : P.RealForm (A.stabilizer Ω)) (F : ℝ → U → G ⧸ A.stabilizer Ω)
    (hs : ∀ i a z, z ∈ (B.c i).target → ∀ᶠ p in 𝓝 (hor z),
      reductionPlots P (A.stabilizer Ω) (C.branch F i a) p) :
    SmoothPotentialVariation C Ω (fun t => formOrbit A Ω ∘ F t) := by
  obtain ⟨φ,hφ,hj⟩ := SmoothOrbit.smoothOrbitPotentials h R M
  intro i z hz
  let r := fun w : ℝ × Rn d => timeLine w.2 w.1
  let q := fun w : ℝ × Rn d => F w.1 (C.lift i w.2)
  have hr (w) : ContDiffAt ℝ ∞ r w :=
    (hor.contDiff.contDiffAt.comp w contDiffAt_snd).add
      (contDiffAt_fst.smul contDiffAt_const)
  have hr₀ : r (0,z) = hor z := by simp [r,timeLine]
  have ht : Tendsto r (𝓝 (0,z)) (𝓝 (hor z)) :=
    hr₀ ▸ (hr (0,z)).continuousAt.tendsto
  have he : q = C.branch F i 1 ∘ r := by
    funext w
    simp only [Function.comp_apply,SheetCover.branch,r,lineTime,lineSpatial,one_smul,q]
  have hq : ∀ᶠ w in 𝓝 ((0:ℝ),z), P.PlotAt q w := by
    filter_upwards [ht.eventually (hs i 1 z hz)] with w hw
    rw [he]
    exact plot_comp (r := r) (q := C.branch F i 1) hw (hr w)
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp
    (show {w | P.PlotAt q w} ∈ 𝓝 ((0:ℝ),z) from hq)
  refine ⟨W,fun w => φ (q w),ho,hw,fun w _ => (hφ (q w)).1,?_,fun w _ => (hφ (q w)).2⟩
  intro c v hv
  exact (hj (show P.PlotAt q v.1 from hW hv.1) c v.2 hv.2).contDiffWithinAt

/-- Criticality for the full Mabuchi energy under compactly supported
equivariant variations of the coefficients in the fixed class. The initial density is subtracted as in
Equivariant.Critical to allow noncompact sources. -/
def MabuchiCritical (C : SheetCover B Γ U) (ρ : Γ →* G) (A : HolAction P n Y)
    (Ω : Forms n Y) (g : U → Forms n Y) : Prop :=
  ∀ H, H 0 = g →
    (∀ t (a : Γ) x, H t (a • x) = A.orbit (H t x) (ρ a)) →
    (∃ L : Set S, IsCompact L ∧ ∀ t y, C.proj y ∉ L → H t y = g y) →
    SmoothFormVariation C Ω H → HasDerivAt (ambientFull C Ω H) 0 0

variable [BorelSpace S] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- In particular, there is no orbit restriction away from time zero.
This version quantifies only over ordinary local smooth potentials. -/
theorem arbitrary_potential_variation (h : Kahler Ω) (M : MomentMap A Ω)
    (I : Induced A Ω R) {ρ : Γ →* G} {f : U → G ⧸ A.stabilizer Ω}
    (hf : SmoothReduction C P f) (ef : ∀ (a : Γ) x, f (a • x) = left (ρ a) (f x))
    (hc : IntrinsicCritical C ρ R I.m f) (H : ℝ → U → Forms n Y)
    (h0 : H 0 = formOrbit A Ω ∘ f)
    (eqv : ∀ t (a : Γ) x, H t (a • x) = A.orbit (H t x) (ρ a))
    (hs : ∃ L : Set S, IsCompact L ∧ ∀ t y, C.proj y ∉ L → H t y = formOrbit A Ω (f y))
    (hp : SmoothPotentialVariation C Ω H) :
    HasDerivAt (ambientFull C Ω H) 0 0 := by
  obtain ⟨L,hL,hs⟩ := hs
  obtain ⟨V,hV⟩ := smooth_variation_covered h eqv hp
  have he : ∀ t y, C.proj y ∉ L → H t y = H 0 y := by
    rw [h0]
    exact hs
  have hk := compact_variation h M I (equation_of_critical h M I hf ef hc) h0 hV hL
    (square_off hL he) (current_off hV he)
  unfold ambientFull
  simpa only [mul_zero] using (hk.const_mul (4 * ((volumeOf Ω).real univ)⁻¹))

theorem critical_iff (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {ρ : Γ →* G} {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f)
    (ef : ∀ (a : Γ) x, f (a • x) = left (ρ a) (f x)) :
    IntrinsicCritical C ρ R I.m f ↔ MabuchiCritical C ρ A Ω (formOrbit A Ω ∘ f) := by
  let _ := leftAction ρ (A.stabilizer Ω)
  constructor
  · intro hc H h0 eqv hs hp
    exact arbitrary_potential_variation h M I hf ef hc H h0 eqv hs ((smoothFormVariation_iff h).mp hp)
  · intro hc
    change Critical C f (reductionPlots P (A.stabilizer Ω)) (metricPull R I.m)
    intro F hv
    let H := fun t => formOrbit A Ω ∘ F t
    have ht : HasDerivAt (ambientFull C Ω H) 0 0 := by
      apply hc H
      · rw [show H 0 = formOrbit A Ω ∘ F 0 from rfl,hv.initial]
      · exact fun t => (equivariance I ρ (F t)).mp (hv.equivariant t)
      · obtain ⟨L,hL,hs⟩ := hv.support
        exact ⟨L,hL,fun t y hy => congrArg (formOrbit A Ω) (hs t y hy)⟩
      · exact (smoothFormVariation_iff h).mpr (orbit_smooth_variation h M R F hv.smooth)
    exact ht.congr_of_eventuallyEq (energy_comparison I hf (ρ := ρ) hv).symm

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
