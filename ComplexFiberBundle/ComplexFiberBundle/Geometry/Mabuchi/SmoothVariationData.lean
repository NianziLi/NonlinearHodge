import ComplexFiberBundle.Geometry.Mabuchi.PotentialVariationSpeed
import ComplexFiberBundle.Geometry.Mabuchi.SheetPairing
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedDensity

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection Equivariant
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
  {η Ω : Forms n Y} {u v w : Y → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] {P : LieChart G E}
  {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}
  {C : SheetCover B Γ U} {H : ℝ → U → Forms n Y} {ρ : Γ →* G}


section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Forms n Y} {x : X} {W : Set X}
    {D : X → X →ₗ[ℝ] (Y → ℝ)}

/-- A smooth representative in the affine charts on potentials modulo
constants. The representative is local in the parameter, global in Y.
No condition on derivatives of the volume, energy, or pairing is imposed. -/
def PotentialPlot (Ω : Forms n Y) (F : X → Forms n Y) (x : X) : Prop :=
  ∃ (W : Set X) (φ : X → Y → ℝ), IsOpen W ∧ x ∈ W ∧
    (∀ w ∈ W, Kahler (F w)) ∧
    (∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => φ u.1 (c.param u.2)) (W ×ˢ c.dom)) ∧
    (∀ w ∈ W, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      F w c z a b = Ω c z a b + 2 * ddc (φ w) c z a b)

structure SpeedChart (Ω : Forms n Y) (F : X → Forms n Y) (W : Set X)
    (D : X → X →ₗ[ℝ] (Y → ℝ)) : Prop where
  openSet : IsOpen W
  member : ∀ w ∈ W, PotentialClass Ω (F w)
  forms : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => F u.1 c u.2) (W ×ˢ c.dom)
  normal : ∀ w ∈ W, ∀ v, NormalAt (F w) (D w v)
  smooth : ∀ v, ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => D u.1 v (c.param u.2)) (W ×ˢ c.dom)
  rate : ∀ w ∈ W, ∀ v, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      fderiv ℝ (fun y => F y c z a b) w v = 2 * ddc (D w v) c z a b

/-- A bilinear form is specified intrinsically by the squared speeds of
the images of all smooth source curves. -/
def ComputesMetric (F : X → Forms n Y) (x : X) (K : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : Prop :=
  (∀ v w, K v w = K w v) ∧
  ∀ (γ : ℝ → X) v, γ 0 = x → HasDerivAt γ v 0 →
    Kahler ((F ∘ γ) 0) ∧ (∃ u, AmbientSpeed (F ∘ γ) u) ∧ square (F ∘ γ) = K v v

def sheetMetric (F : X → Forms n Y) (x : X) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  Classical.epsilon (ComputesMetric F x)

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma polarization_unique {K L : X →ₗ[ℝ] X →ₗ[ℝ] ℝ}
    (hk : ∀ v w, K v w = K w v) (hl : ∀ v w, L v w = L w v)
    (h : ∀ v, K v v = L v v) (v w : X) : K v w = L v w := by
  have ha := h (v+w)
  simp only [map_add,LinearMap.add_apply,hk w v,hl w v,h v,h w] at ha
  linarith

omit [ConnectedSpace Y] in
lemma SpeedChart.velocity (hs : SpeedChart Ω F W D) (hx : x ∈ W)
    {γ : ℝ → X} {a : X} (hγ : γ 0 = x) (ha : HasDerivAt γ a 0) :
    AmbientSpeed (F ∘ γ) ((2:ℝ) • D x a) := by
  have hn := hs.normal x hx a
  have hk := (hs.member x hx).2.1
  refine ⟨twice_smooth hn.1,?_,?_⟩
  · change (∫ y, 2 * D x a y ∂volumeOf (F (γ 0))) = 0
    rw [hγ,VolumeComparison.volumeOf_eq_dV hk,integral_const_mul,hn.2,mul_zero]
  · intro c z hz u v
    have hs' := (hs.forms c).contDiffAt ((hs.openSet.prod c.openDom).mem_nhds
        (show (x,z) ∈ W ×ˢ c.dom from ⟨hx,hz⟩))
    have h1 : ContDiffAt ℝ ∞ (fun y => F y c z) x :=
      hs'.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have h2 : DifferentiableAt ℝ (fun y => F y c z u v) x :=
      ((h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [twice_ddc hn.1 c z hz,← hs.rate x hx a c z hz]
    rw [← hγ] at h2 ⊢
    exact h2.hasFDerivAt.comp_hasDerivAt 0 ha

lemma SpeedChart.square_formula (hs : SpeedChart Ω F W D) (hx : x ∈ W)
    {γ : ℝ → X} {a : X} (hγ : γ 0 = x) (ha : HasDerivAt γ a 0) :
    square (F ∘ γ) = potentialMetric (F x) (D x a) (D x a) := by
  have hk : Kahler ((F ∘ γ) 0) := by
    rw [Function.comp_apply,hγ]
    exact (hs.member x hx).2.1
  rw [square_eq hk (hs.velocity hx hγ ha),Function.comp_apply,hγ]
  have h : (fun y => ((2:ℝ) • D x a) y * ((2:ℝ) • D x a) y) =
      fun y => 4 * (D x a y * D x a y) := by
    funext y
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [potentialMetric,h,integral_const_mul,potentialMetric]
  ring

lemma PotentialPlot.chart (h : Kahler Ω) (hp : PotentialPlot Ω F x) :
    ∃ W D, x ∈ W ∧ SpeedChart Ω F W D := by
  obtain ⟨W,φ,ho,hx,hk,hp,he⟩ := hp
  have hf := local_potential_coefficients ho h hp he
  have hm := local_potential_inClass ho h hk hp he
  obtain ⟨D,hn,hd,hr⟩ := local_potential_speed ho hm hf hp he
  exact ⟨W,D,hx,ho,hm,hf,hn,hd,hr⟩

lemma SpeedChart.metric (hs : SpeedChart Ω F W D) (hx : x ∈ W) :
    ComputesMetric F x (sheetMetric F x) ∧
    ∀ v w, sheetMetric F x v w = potentialMetric (F x) (D x v) (D x w) := by
  have hk := (hs.member x hx).2.1
  obtain ⟨K,hK,hKs⟩ := chart_bilinear hk (hs.normal x hx)
  have hk' : ComputesMetric F x K := by
    refine ⟨hKs,?_⟩
    intro γ v hγ hv
    refine ⟨?_,⟨_,hs.velocity hx hγ hv⟩,?_⟩
    · rwa [Function.comp_apply,hγ]
    · rw [hs.square_formula hx hγ hv,hK]
  have hm : ComputesMetric F x (sheetMetric F x) :=
    Classical.epsilon_spec (p := ComputesMetric F x) ⟨K,hk'⟩
  refine ⟨hm,?_⟩
  have hu (v : X) : sheetMetric F x v v = K v v := by
    have hzero : x + (0:ℝ) • v = x := by simp
    have hv := square_linearPath x v
    exact (hm.2 _ v hzero hv).2.2.symm.trans (hk'.2 _ v hzero hv).2.2
  exact fun v w => (polarization_unique hm.1 hKs hu v w).trans (hK v w)

lemma SpeedChart.smooth_metric (hs : SpeedChart Ω F W D) (hx : x ∈ W)
    (v w : X) : ContDiffAt ℝ ∞ (fun y => sheetMetric F y v w) x := by
  have hp := family_pair_smooth (p := fun y => D y v) (q := fun y => D y w)
    hs.openSet (fun y hy => (hs.member y hy).2.1) hs.forms (hs.smooth v) (hs.smooth w)
  refine (hp.contDiffAt (hs.openSet.mem_nhds hx)).congr_of_eventuallyEq ?_
  exact (eventually_mem_set.mpr (hs.openSet.mem_nhds hx)).mono
    fun y hy => (hs.metric hy).2 v w

end

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection Equivariant
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
  {η Ω : Forms n Y} {u v w : Y → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] {P : LieChart G E}
  {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}
  {C : SheetCover B Γ U} {H : ℝ → U → Forms n Y} {ρ : Γ →* G}


/-- Arbitrary smooth maps into the full Kähler class, in the local
potential model of Section 5. The test is joint smoothness on source
times fiber, with arbitrary parameter-dependent additive constants. -/
def SmoothPotentialVariation (C : SheetCover B Γ U) (Ω : Forms n Y)
    (H : ℝ → U → Forms n Y) : Prop :=
  ∀ i z, z ∈ (B.c i).target → PotentialPlot Ω (sheetPlot C H i) (0,z)

def mixedCovector (C : SheetCover B Γ U) (H : ℝ → U → Forms n Y)
    (i : S) (z : Rn d) : Rn d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((sheetMetric (sheetPlot C H i) (0,z)).flip (1,0)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Rn d)).toLinearMap)

lemma SmoothPotentialVariation.local_metric (h : Kahler Ω)
    (hs : SmoothPotentialVariation C Ω H) (i : S) (z : Rn d)
    (hz : z ∈ (B.c i).target) :
    ∀ᶠ p in 𝓝 ((0:ℝ),z),
      ComputesMetric (sheetPlot C H i) p (sheetMetric (sheetPlot C H i) p) ∧
        ∀ v w, ContDiffAt ℝ ∞ (fun y => sheetMetric (sheetPlot C H i) y v w) p := by
  obtain ⟨W,D,hz',hc⟩ := (hs i z hz).chart h
  filter_upwards [hc.openSet.mem_nhds hz'] with p hp
  exact ⟨(hc.metric hp).1,hc.smooth_metric hp⟩

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
lemma SmoothPotentialVariation.energy (h : Kahler Ω)
    (he : ∀ t (a : Γ) x, H t (a • x) = A.orbit (H t x) (ρ a))
    (hs : SmoothPotentialVariation C Ω H) :
    Families.Regular (fun t i => energyTerm B i (spatialSquare C H i) t) := by
  apply energy_regular B _ (fun i => sheetMetric (sheetPlot C H i))
  · intro i
    exact (hs.local_metric h i _ ((B.c i).map_source (B.center i))).mono fun _ hp => hp.2
  · intro i
    have hm := hs.local_metric h i _ ((B.c i).map_source (B.center i))
    have ht : Tendsto (fun p : ℝ × S => (p.1,B.c i p.2))
        (𝓝 ((0:ℝ),i)) (𝓝 ((0:ℝ),B.c i i)) :=
      (continuousAt_fst.prodMk (((B.c i).continuousAt (B.center i)).comp continuousAt_snd)).tendsto
    have hg : ∀ᶠ p in 𝓝 ((0:ℝ),i), p.2 ∈ (B.c i).source :=
      (continuous_snd.tendsto ((0:ℝ),i)) ((B.c i).open_source.mem_nhds (B.center i))
    filter_upwards [hg,ht.eventually hm] with p hp hp'
    intro v
    have hk := sheet_change (C := C) he p.2 i p.2 (B.center p.2) hp p.1
      (Pj := sheetMetric (sheetPlot C H i) (p.1,B.c i p.2)) hp'.1.2 (0,v)
    unfold spatialSquare
    simpa only [sheetPlot,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,
      Function.comp_def,ray_basePoint_lift] using hk

lemma SmoothPotentialVariation.evaluated (h : Kahler Ω)
    (hs : SmoothPotentialVariation C Ω H) (i : S) :
    ∃ V, Evaluations Ω C H i (spatialSquare C H i) (mixedCovector C H i) V := by
  obtain ⟨W,D,hx,hc⟩ := (hs i _ ((B.c i).map_source (B.center i))).chart h
  refine ⟨_,make_evaluations (F := sheetPlot C H i) (D := D) rfl
    hc.openSet hx hc.member hc.forms hc.normal hc.smooth hc.rate ?_⟩
  intro z hz v
  exact (hc.metric hz).2 (0,v) (1,0)

/-- No assumptions on the current, metric derivatives, or energy
density are used to obtain the data for integration by parts. -/
theorem smooth_variation_covered (h : Kahler Ω)
    (he : ∀ t (a : Γ) x, H t (a • x) = A.orbit (H t x) (ρ a))
    (hs : SmoothPotentialVariation C Ω H) :
    ∃ V, VariationData Ω C H (spatialSquare C H) (mixedCovector C H) V := by
  choose V hV using hs.evaluated h
  refine ⟨V,hV,hs.energy h he,?_,?_⟩
  · intro i z hz v
    have hm := (hs.local_metric h i z hz).self_of_nhds.2 (0,v) (1,0)
    exact hm.comp z (contDiffAt_const.prodMk contDiffAt_id)
  · intro i j s hi hj v
    have hi' := (hs.local_metric h i _ ((B.c i).map_source hi)).self_of_nhds.1
    have hj' := (hs.local_metric h j _ ((B.c j).map_source hj)).self_of_nhds.1
    exact mixed_change (C := C) (Pi := sheetMetric (sheetPlot C H i) (0,B.c i s))
      (Pj := sheetMetric (sheetPlot C H j) (0,B.c j s)) he i j s hi hj 0 hi' hj' v

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
