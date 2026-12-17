import ComplexFiberBundle.Geometry.Mabuchi.OrbitKillingVariations
import ComplexFiberBundle.Geometry.Mabuchi.OrbitEnergy
import ComplexFiberBundle.Geometry.Mabuchi.OrbitLocalCoordinates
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

open KillingAtOrigin KillingVariation
variable {K : Subgroup G}

abbrev leftAction (ρ : Γ →* G) (K : Subgroup G) : MulAction Γ (G ⧸ K) where
  smul a q := left (ρ a) q
  one_smul q := show left (ρ 1) q = q by rw [map_one,left,one_mul,project_rep]
  mul_smul a b q := show left (ρ (a*b)) q = left (ρ a) (left (ρ b) q) by
    rw [map_mul,show left (ρ a) (left (ρ b) q) =
      project K (ρ a * (ρ b * rep q)) from left_project K _ _,← mul_assoc]
    rfl

def reductionPlots (P : LieChart G E) (K : Subgroup G)
    (q : Joint d → G ⧸ K) (p : Joint d) : Prop := P.PlotAt q p

omit [IsScalarTower ℝ ℂ E] in
lemma stable_reduction (P : LieChart G E) (ρ : Γ →* G) (K : Subgroup G) :
    let _ := leftAction ρ K
    Stable Γ (reductionPlots (d := d) P K) := by
  intro _ a q r φ p hφ hq he
  obtain ⟨s,hs,he'⟩ := plot_left (plot_comp (q := q) (r := φ) hq hφ) (ρ a)
  exact ⟨s,hs,he.trans he'⟩

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
lemma base_smooth {f : U → G ⧸ K} (hf : SmoothReduction C P f) :
    ∀ i a z, z ∈ (B.c i).target → ∀ᶠ p in 𝓝 (hor z),
      reductionPlots P K (C.branch (fun _ => f) i a) p := by
  intro i a z hz
  filter_upwards [(spatialAt z).eventually ((B.c i).open_target.mem_nhds hz)] with p hp
  exact plot_comp (r := spatial) (hf i a _ hp) spatial.contDiff.contDiffAt

def IntrinsicCritical (C : SheetCover B Γ U) (ρ : Γ →* G)
    (R : P.RealForm K) (m : MetricTensor P K) (f : U → G ⧸ K) : Prop :=
  let _ := leftAction ρ K
  Critical C f (reductionPlots P K) (metricPull R m)

def IntrinsicVariation (C : SheetCover B Γ U) (ρ : Γ →* G)
    (P : LieChart G E) (f : U → G ⧸ K) (F : ℝ → U → G ⧸ K) : Prop :=
  let _ := leftAction ρ K
  Variation C f (reductionPlots P K) F

omit [IsScalarTower ℝ ℂ E] in
lemma variation_slices [T2Space S] {ρ : Γ →* G} {f : U → G ⧸ K}
    {F : ℝ → U → G ⧸ K} (hf : SmoothReduction C P f)
    (hv : IntrinsicVariation C ρ P f F) :
    ∀ᶠ t in 𝓝 (0:ℝ), SmoothReduction C P (F t) := by
  let _ := leftAction ρ K
  have hV : Variation C f (reductionPlots P K) F := hv
  filter_upwards [hV.uniformTime (stable_reduction P ρ K) (base_smooth hf)] with t ht
  intro i a z hz
  let r (y : Rn d) := timeLine y t
  have hr : ContDiffAt ℝ ∞ r z := hor.contDiff.contDiffAt.add contDiffAt_const
  have hh := plot_comp (q := C.branch F i a) (r := r) (ht i a z hz) hr
  simpa only [Function.comp_def,SheetCover.branch,r,lineTime,lineSpatial] using hh

section
variable [T2Space S]

omit [T2Space S] in
lemma critical_derivative {ρ : Γ →* G} {R : P.RealForm K}
    {m : MetricTensor P K} {f : U → G ⧸ K}
    (hc : IntrinsicCritical C ρ R m f)
    (F : ℝ → U → G ⧸ K) (hF : IntrinsicVariation C ρ P f F) :
    HasDerivAt (fun t => 2 * ∫ s,
      sourceHalf C R m F t s - sourceHalf C R m F 0 s ∂μ) 0 0 := by
  simp only [sourceHalf_eq]
  exact hc F hF

variable [FiniteDimensional ℝ E]

/-- Compactly supported variations along infinitesimal isometries
give the weak divergence equation in any one chart and on any sheet. -/
lemma current_test (I : Induced A Ω R) {ρ : Γ →* G}
    {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f)
    (ef : ∀ (a : Γ) x, f (a • x) = left (ρ a) (f x))
    (hc : IntrinsicCritical C ρ R I.m f) (L : P.Exponential) (i : S) (a : Γ) (Z : E)
    (χ : Rn d → ℝ) (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (B.c i).target) :
    (∫ x in (B.c i).target, ∑ b, fderiv ℝ χ x (unitVec b) *
      J B R I.m i (fun z => f (a • C.lift i z)) Z b x) = 0 := by
  let _ := leftAction ρ (A.stabilizer Ω)
  let q := fun z => f (a • C.lift i z)
  have hq : ∀ z ∈ (B.c i).target, P.PlotAt q z := hf i a
  let Q := deform L Z χ q
  have hp : ∀ z ∈ (B.c i).target,
      ∀ᶠ p in 𝓝 (hor z), reductionPlots P (A.stabilizer Ω)
        (fun w => Q (tm w) (spatial w)) p := by
    intro z hz
    filter_upwards [(spatialAt z).eventually ((B.c i).open_target.mem_nhds hz)] with p hp
    exact exp_plot L Z (ψ := fun w : Joint d => tm w * χ (spatial w)) (q := q ∘ spatial)
      (tm.contDiff.contDiffAt.mul (hχ.contDiffAt.comp _ spatial.contDiff.contDiffAt))
      (plot_comp (r := spatial) (hq _ hp) spatial.contDiff.contDiffAt)
  obtain ⟨F,hF,hin,hout⟩ := extendCompact C (stable_reduction P ρ _) (base_smooth hf)
    ef i a Q hp hK hs (fun z _ => deform_fixed L Z χ q 0 z (zero_mul _))
    (fun t z _ hz => deform_fixed L Z χ q t z
      (by rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]))
  have ev (t : ℝ) (z : Rn d) (hz : z ∈ (B.c i).target) :
      sourceHalf C R I.m F t ((B.c i).symm z) = energy B R I.m i (Q t) z := by
    apply energy_of_branch B C ρ I (hF.equivariant t) i a hz (hin t)
    exact exp_plot L Z (ψ := fun w => t * χ w)
      (contDiffAt_const.mul hχ.contDiffAt) (hq z hz)
  obtain ⟨D,H,hd,hh,hoff,hpoly,he⟩ := energy_polynomial B I L Z (i := i) hq hχ hK
    (subset_tsupport χ)
  have hzero : Q 0 = q := funext (fun z => deform_fixed L Z χ q 0 z (zero_mul _))
  have hclosed : IsClosed ((B.c i).symm '' tsupport χ) :=
    (hK.image_of_continuousOn ((B.c i).continuousOn_symm.mono hs)).isClosed
  let r := fun t s => sourceHalf C R I.m F t s - sourceHalf C R I.m F 0 s
  have hout' (t : ℝ) (s : S) (h : s ∉ (B.c i).source) : r t s = 0 := by
    have ht : s ∉ (B.c i).symm '' tsupport χ := by
      rintro ⟨z,hz,rfl⟩
      exact h ((B.c i).map_target (hs hz))
    exact sub_eq_zero.mpr ((energy_off_support B C R I.m hclosed (hout t) ht).trans
      (energy_off_support B C R I.m hclosed (hout 0) ht).symm)
  have hchart (t : ℝ) (z : Rn d) (hz : z ∈ (B.c i).target) :
      r t ((B.c i).symm z) = t * D z + t ^ 2 * H z := by
    rw [show r t ((B.c i).symm z) = _ from
      congrArg₂ (· - ·) (ev t z hz) (ev 0 z hz),hzero]
    exact hpoly t z hz
  have hi := chart_integral B i hK hs hd hh hoff hout' hchart (critical_derivative hc F hF)
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun (B.c i).open_target.measurableSet
  intro z hz
  exact (he z hz).symm

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℂ E]

theorem equation_of_critical (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {ρ : Γ →* G} {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f)
    (ef : ∀ (a : Γ) x, f (a • x) = left (ρ a) (f x))
    (hc : IntrinsicCritical C ρ R I.m f) : IntrinsicEquation C R I.m f := by
  obtain ⟨L⟩ := exponential_nonempty P
  apply (intrinsic_divergence_iff h M I hf).mpr
  intro x Z
  let i := C.proj x
  let a := C.turn x
  let q := fun z => f (a • C.lift i z)
  have hz := (B.c i).map_source (B.center i)
  have hw := ChartFundamentalLemma.chartFundamentalLemma B i (B.c i i) hz
    (J B R I.m i q Z) (fun b z h => J_smooth B I h (hf i a z h) Z b)
    (current_test I hf ef hc L i a Z)
  have he : flux B R I.m q Z (fun _ => 1) i = J B R I.m i q Z := by
    funext b z
    simp only [flux,J,one_mul]
  change B.divAt (flux B R I.m q Z (fun _ => 1)) i (B.c i i) = 0
  rw [MetricAtlas.divAt,he,hw,mul_zero]

end

/-- The canonical energy uses the differential of the form itself.
Its normalized velocity is unique, so a smooth family's presentation
does not enter the energy. In the real convention the velocity giving
the derivative of the Kähler form is twice the potential velocity. -/
def square (γ : ℝ → Forms n Y) : ℝ :=
  let w := Classical.epsilon (AmbientSpeed γ)
  potentialMetric (γ 0) w w / 4

def spatialSquare (C : SheetCover B Γ U) (H : ℝ → U → Forms n Y) (i : S)
    (t : ℝ) (v : Rn d) : ℝ :=
  square (H t ∘ ray C (basePoint C i) v)

def ambientFull (C : SheetCover B Γ U) (Ω : Forms n Y)
    (H : ℝ → U → Forms n Y) (t : ℝ) : ℝ :=
  (4 * ((volumeOf Ω).real univ)⁻¹) *
    ∫ i, energyTerm B i (spatialSquare C H i) t - energyTerm B i (spatialSquare C H i) 0 ∂μ

lemma square_eq {γ : ℝ → Forms n Y} (h : Kahler (γ 0))
    (hw : AmbientSpeed γ w) : square γ = potentialMetric (γ 0) w w / 4 := by
  have he : Classical.epsilon (AmbientSpeed γ) = w :=
    AmbientSpeed.unique h (Classical.epsilon_spec ⟨w,hw⟩) hw
  simp only [square,he]

theorem square_potential {γ : ℝ → Forms n Y} {W : Set ℝ} {p : ℝ → Y → ℝ}
    (h : ClassGeometry.FormCurve Ω W γ p) (hs : W ∈ 𝓝 (0:ℝ)) :
    square γ = potentialMetric (γ 0) (p 0) (p 0) := by
  have h0 := mem_of_mem_nhds hs
  have hn := h.velocity 0 h0
  have hk := (h.inClass 0 h0).2.1
  have hh : AmbientSpeed γ ((2:ℝ) • p 0) := by
    refine ⟨twice_smooth hn.1,?_,?_⟩
    · change (∫ y, 2 * p 0 y ∂volumeOf (γ 0)) = 0
      rw [VolumeComparison.volumeOf_eq_dV hk,integral_const_mul,hn.2,mul_zero]
    · intro c z hz a b
      rw [twice_ddc hn.1 c z hz]
      exact h.rate 0 h0 c z hz a b
  rw [square_eq hk hh]
  have he : (fun y => ((2:ℝ) • p 0) y * ((2:ℝ) • p 0) y) =
      fun y => 4 * (p 0 y * p 0 y) := by
    funext y
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [potentialMetric,he,integral_const_mul,potentialMetric]
  ring

omit [ConnectedSpace Y] in
lemma orbit_mass (A : HolAction P n Y) (Ω : Forms n Y)
    (q : G ⧸ A.stabilizer Ω) :
    (volumeOf (formOrbit A Ω q)).real univ = (volumeOf Ω).real univ := by
  let s := A.back (rep q)
  have he : Measure.map s.e (volumeOf (pull s Ω)) univ =
      volumeOf Ω univ := by rw [volume_map]
  rw [Measure.map_apply s.e.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ] at he
  exact congrArg ENNReal.toReal he

lemma orbit_square (I : Induced A Ω R) {q : Rn d → G ⧸ A.stabilizer Ω}
    {z : Rn d} (hq : P.PlotAt q z) (v : Rn d) :
    4 * ((volumeOf Ω).real univ)⁻¹ *
      square (fun s : ℝ => formOrbit A Ω (q (z+s • v))) = KillingVariation.gram R I.m q z v v := by
  let b := speed R q z v
  let γ := fun s : ℝ => formOrbit A Ω (q (z+s • v))
  have hz : γ 0 = formOrbit A Ω (q z) := by simp [γ]
  have hs : AmbientSpeed γ (I.D (q z) b) := by
    refine ⟨(I.normalized _ _).1,?_,?_⟩
    · rw [hz]
      exact (I.normalized _ _).2
    · simpa only [zero_smul,add_zero] using I.differential (speed_spec R hq v)
  have hk := (I.inClass (q z)).2.1
  have he := square_eq (show Kahler (γ 0) by rw [hz];exact hk) hs
  rw [he,hz,KillingVariation.gram,I.pairing,orbitL2Pairing,orbit_mass A Ω,
    VolumeComparison.volumeOf_eq_dV hk,potentialMetric]
  unfold b
  ring

lemma orbit_density (I : Induced A Ω R) {F : ℝ → U → G ⧸ A.stabilizer Ω}
    {t : ℝ} (hf : SmoothReduction C P (F t)) (i : S) :
    4 * ((volumeOf Ω).real univ)⁻¹ *
      energyTerm B i (spatialSquare C (fun t => formOrbit A Ω ∘ F t) i) t =
      2 * sourceHalf C R I.m F t i := by
  let q := fun z => F t ((1:Γ) • C.lift i z)
  let z := B.c i i
  have hq : P.PlotAt q z := hf i 1 _ ((B.c i).map_source (B.center i))
  have hsq (v : Rn d) : 4 * ((volumeOf Ω).real univ)⁻¹ *
      spatialSquare C (fun t => formOrbit A Ω ∘ F t) i t v = KillingVariation.gram R I.m q z v v := by
    have hc : C.turn (basePoint C i) = 1 := center_turn C i
    simp only [spatialSquare,Function.comp_def,ray,hc,basePoint_proj]
    exact orbit_square I hq v
  obtain ⟨T,hT⟩ := linear_speed R hq
  have hs (v : Rn d) : speed R q z v = T v :=
    speed_eq I (hT _ (by simp only [zero_smul,add_zero]) v
      (by simpa using dirHas (differentiableAt_id (𝕜 := ℝ) (x := z)) v))
  simp only [energyTerm,sourceHalf,energy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm, mul_sub,mul_sub (4 * ((volumeOf Ω).real univ)⁻¹),hsq,hsq,hsq]
  change _ = 2 * (B.g i z a b * (2⁻¹ * KillingVariation.gram R I.m q z (unitVec a) (unitVec b)))
  simp only [KillingVariation.gram,hs,map_add,LinearMap.add_apply]
  rw [I.symmetric (q z) (T (unitVec b)) (T (unitVec a))]
  ring

section
variable [T2Space S]

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma square_congr {p q : ℝ → Forms n Y} (he : p =ᶠ[𝓝 0] q) :
    square p = square q := by
  have h₁ {F G : ℝ → Forms n Y} (h : F =ᶠ[𝓝 0] G) {v} (hv : AmbientSpeed F v) :
      AmbientSpeed G v := by
    refine ⟨hv.1,?_,?_⟩
    · rw [← h.eq_of_nhds]
      exact hv.2.1
    · intro c z hz a b
      exact (hv.2.2 c z hz a b).congr_of_eventuallyEq
        (h.mono fun t ht => congrArg (fun X : Forms n Y => X c z a b) ht.symm)
  have hh : AmbientSpeed p = AmbientSpeed q :=
    funext fun _ => propext ⟨h₁ he,h₁ he.symm⟩
  simp only [square,hh,he.eq_of_nhds]

variable {H : ℝ → U → Forms n Y} {L : Set S}
  {J : S → Rn d → Rn d →L[ℝ] ℝ} {V : S → Y → ℝ}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma square_off (hL : IsCompact L) (hs : ∀ t y, C.proj y ∉ L → H t y = H 0 y)
    (t : ℝ) (i : S) (hi : i ∉ L) :
    spatialSquare C H i t = spatialSquare C H i 0 := by
  funext v
  apply square_congr
  let r := fun t : ℝ => B.c i i + t • v
  have h0 : r 0 = B.c i i := by simp [r]
  have ht : Tendsto r (𝓝 0) (𝓝 (B.c i i)) :=
    h0 ▸ (show ContinuousAt r 0 from continuousAt_const.add
      (continuousAt_id.smul continuousAt_const)).tendsto
  have hz := (B.c i).map_source (B.center i)
  have hy := ((B.c i).symm.continuousAt hz).tendsto
  rw [(B.c i).left_inv (B.center i)] at hy
  filter_upwards [ht.eventually ((B.c i).open_target.mem_nhds hz),
    ht.eventually (hy.eventually (hL.isClosed.isOpen_compl.mem_nhds hi))] with s hz' h'
  apply hs
  rw [ray,C.deck,basePoint_proj,C.inverse _ _ hz']
  exact h'

omit [T2Space S] in
lemma field_off (hV : VariationData Ω C H (spatialSquare C H) J V)
    (hs : ∀ t y, C.proj y ∉ L → H t y = H 0 y) (i : S) (hi : i ∉ L) :
    V i = 0 := by
  obtain ⟨W,T,p,q,hw,ht,h,_,he,_⟩ := hV.evaluations i 0
  let x := ray C (basePoint C i) 0 0
  have hx : C.proj x = i := by simp [x,ray_zero,basePoint_proj]
  have hc : ClassGeometry.FormCurve Ω T (fun t => H t x) (q 0) := h.dt 0 hw
  have hzero : AmbientSpeed (fun t => H t x) 0 := by
    refine ⟨⟨continuous_const,fun _ => contDiffOn_const⟩,?_,?_⟩
    · simp
    · intro c z hz a b
      have hh : (fun t => H t x c z a b) = fun _ : ℝ => H 0 x c z a b :=
        funext fun t => congrArg (fun X : Forms n Y => X c z a b)
          (hs t x (by rw [hx];exact hi))
      rw [hh]
      simpa [ddc,Function.comp_def] using hasDerivAt_const (0:ℝ) (H 0 x c z a b)
  have hv := speed_normalized hc (h.openT.mem_nhds ht) hzero
  rw [he] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left (by norm_num)

omit [T2Space S] in
lemma current_off (hV : VariationData Ω C H (spatialSquare C H) J V)
    (hs : ∀ t y, C.proj y ∉ L → H t y = H 0 y) (i : S) (z : Rn d)
    (hz : z ∈ (B.c i).target) (hz' : (B.c i).symm z ∉ L) : J i z = 0 := by
  let s := (B.c i).symm z
  have he (v : Rn d) : J s (B.c s s) v = 0 := by
    obtain ⟨W,T,p,q,_,_,_,_,hv,_,hj⟩ := hV.evaluations s v
    have hh := hj.self_of_nhds
    rw [zero_smul,add_zero,hv,field_off hV hs s hz'] at hh
    simpa [potentialMetric] using hh
  ext v
  have hc := hV.change i s s ((B.c i).map_target hz) (B.center s) v
  rw [he,show B.c i s = z from (B.c i).right_inv hz] at hc
  exact hc

end

variable [T2Space S] [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

/-- Joint smoothness on every lifted spacetime chart in coefficients
of the Kähler forms. This asks for no group lift. -/
def JointFamily (C : SheetCover B Γ U) (H : ℝ → U → Forms n Y) : Prop :=
  ∀ i a z, z ∈ (B.c i).target → ∀ᶠ p in 𝓝 (hor z),
    ∀ (c : Patch n Y) y, y ∈ c.dom → ∀ u v,
      ContDiffAt ℝ ∞ (fun w : Joint d × Coord n => C.branch H i a w.1 c w.2 u v) (p,y)

omit [T2Space S] in
lemma joint_iff (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (F : ℝ → U → G ⧸ A.stabilizer Ω) :
    JointFamily C (fun t => formOrbit A Ω ∘ F t) ↔
      ∀ i a z, z ∈ (B.c i).target → ∀ᶠ p in 𝓝 (hor z),
        reductionPlots P (A.stabilizer Ω) (C.branch F i a) p := by
  unfold JointFamily reductionPlots
  simp only [fun i a p => OrbitCharts.plotAt_iff_joint A h R (C.branch F i a) p]
  rfl

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma energy_comparison (I : Induced A Ω R) {ρ : Γ →* G}
    {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f)
    {F : ℝ → U → G ⧸ A.stabilizer Ω} (hv : IntrinsicVariation C ρ P f F) :
    ambientFull C Ω (fun t => formOrbit A Ω ∘ F t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => 2 * ∫ i, energyDensity C (metricPull R I.m) F t i -
        energyDensity C (metricPull R I.m) F 0 i ∂μ) := by
  have hg := variation_slices hf hv
  filter_upwards [hg] with t ht
  unfold ambientFull
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [mul_sub,mul_sub,orbit_density I ht,orbit_density I hg.self_of_nhds,sourceHalf_eq,sourceHalf_eq]

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
