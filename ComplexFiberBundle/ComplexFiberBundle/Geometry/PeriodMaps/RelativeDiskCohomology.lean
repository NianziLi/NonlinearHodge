import ComplexFiberBundle.Geometry.PeriodMaps.MovingHolomorphicBasis
import ComplexFiberBundle.Geometry.PeriodMaps.MovingDiskOverlaps
import ComplexFiberBundle.Geometry.PeriodMaps.FiberChartRegularity
import ComplexFiberBundle.Geometry.PeriodMaps.FlatClassExtension

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open CechEstimate Equations

variable {I D E X S : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace S]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {f : X → S} {s : S} {U : Opens X}
local instance standardPlane : ChartedSpace (E × ℂ) (E × ℂ) := chartedSpaceSelf _

/-- Simultaneous lifts for the proposed frame and a given right hand side.
All functions in this record are unrestricted. Only their differences on
the overlap sets need to be holomorphic. -/
structure MovingData (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (f : X → S) (s : S)
    (p : Code (oxCoeff D X) U) (q : I → Code (oxCoeff D X) U) where
  A : Finset (MovingDisk D E f s)
  covers : ∀ x : CurveFiber f s, ∃ i : A, x.val ∈ i.val.inner
  sub : ∀ i : A, i.val.source ⊆ U
  a : A → X → ℂ
  b : I → A → X → ℂ
  lhs : Represents p (fun i : A => i.val.source) a
  rhs : ∀ i, Represents (q i) (fun j : A => j.val.source) (b i)

namespace MovingData
variable {p : Code (oxCoeff D X) U} {q : I → Code (oxCoeff D X) U}
  (m : MovingData E f s p q)

def point (j : m.A × m.A) (t : E) (z : ℂ) := j.1.val.param t z

def diff (r : m.A → X → ℂ) (j : m.A × m.A) (t : E) (z : ℂ) :=
  r j.1 (m.point j t z) - r j.2 (m.point j t z)

variable [T2Space X]

def rows : Rows E (I → ℂ) m.A (m.A × m.A) where
  K j := j.1.val.K j.2.val
  compact j := j.1.val.compact_K j.2.val
  left j := j.1
  right j := j.2
  sub _ _ hz := by simpa [Disk,Metric.mem_closedBall] using hz.1
  cover i z hz := by
    obtain ⟨k,hk⟩ := MovingDisk.K_cover m.covers i z hz
    exact ⟨(i,k),rfl,hk⟩
  w j t z := j.2.val.read (m.point j t z)
  M j t z := ∑ i, m.diff (m.b i) j t z •
    (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ)
  normal := 0

theorem rows_matrix (j : m.A × m.A) (t : E) (z : ℂ) (c : I → ℂ) :
    m.rows.M j t z c = ∑ i, c i * m.diff (m.b i) j t z := by
  simp [rows,mul_comm]

theorem diff_hol {p' : Code (oxCoeff D X) U} {r : m.A → X → ℂ}
    (hr : Represents p' (fun i : m.A => i.val.source) r)
    (j : m.A × m.A) (z : ℂ) (hz : z ∈ m.rows.K j) :
    ∀ᶠ x in 𝓝 (chartAt E s s,z),
      DifferentiableAt ℂ (Function.uncurry (m.diff r j)) x := by
  filter_upwards [j.1.val.regular z hz.1,j.1.val.K_near j.2.val hz] with x hx hm
  have he := hr.difference (m.sub j.1 hx.2.1) (i := j.1) (j := j.2) hx.2.1 hm.1
  change ∀ᶠ y in 𝓝 (m.point j x.1 x.2),
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (r j.1 - r j.2) y at he
  exact (contMDiffAt_iff_contDiffAt.mp (he.self_of_nhds.comp x hx.1)).differentiableAt (by simp)

theorem regular : m.rows.Regular (chartAt E s s) := by
  constructor
  · intro j z hz
    exact lt_of_le_of_lt hz.2.2 (by norm_num : (3:ℝ)/4 < 1)
  · intro j z hz
    filter_upwards [j.1.val.regular z hz.1,j.1.val.K_near j.2.val hz] with x hx hm
    exact (contMDiffAt_iff_contDiffAt.mp
      ((j.2.val.read_hol _ hm.1).comp x hx.1)).differentiableAt (by simp)
  · intro j z hz
    filter_upwards [eventually_all.mpr (fun i => m.diff_hol (m.rhs i) j z hz)] with x hx
    exact DifferentiableAt.fun_sum fun i _ =>
      (hx i).smul (differentiableAt_const (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ))

theorem data_regular : m.rows.DataRegular (m.diff m.a) (chartAt E s s) :=
  m.diff_hol m.lhs

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]

omit [T2Space X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem choose (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (family : SmoothProjectiveCurves f) (s : S) (hU : ∀ y : CurveFiber f s, y.val ∈ U)
    (p : Code (oxCoeff D X) U) (q : I → Code (oxCoeff D X) U) :
    Nonempty (MovingData E f s p q) := by
  choose W hW hsub a b hl using fun y : CurveFiber f s => joint_lifts p q y.val (hU y)
  obtain ⟨A,hA,hc⟩ := MovingDisk.cover hf surj dim family s W hW
  exact ⟨⟨A,hc,fun i => (hA i).trans (hsub i.val.center),
    fun j => a j.val.center,fun i j => b j.val.center i,
    fun i x _ hx => (hl i.val.center x (hA i hx)).1,
    fun k i x _ hx => (hl i.val.center x (hA i hx)).2 k⟩⟩

omit [Fintype I] [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
/-- Each moving coordinate disk extends past its closed unit disk, uniformly
for all sufficiently small parameters. -/
theorem param_near :
    ∀ᶠ t in 𝓝 (chartAt E s s), ∀ i : m.A, ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ᶠ w in 𝓝 z,
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,D) ⊤ (i.val.param t) w ∧
      i.val.param t w ∈ i.val.source ∧ f (i.val.param t w) = (chartAt E s).symm t ∧
      i.val.read (i.val.param t w) = w := by
  apply eventually_all.mpr
  intro i
  have h : ∀ᶠ t in 𝓝 (chartAt E s s), ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ᶠ p in 𝓝 (t,z),
      ContMDiffAt 𝓘(ℂ,E × ℂ) 𝓘(ℂ,D) ⊤ (Function.uncurry i.val.param) p ∧
      i.val.param p.1 p.2 ∈ i.val.source ∧ f (i.val.param p.1 p.2) = (chartAt E s).symm p.1 ∧
        i.val.read (i.val.param p.1 p.2) = p.2 :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz =>
      (i.val.regular z (by simpa [Metric.mem_closedBall] using hz)).eventually_nhds
  filter_upwards [h] with t ht
  intro z hz
  have he : ContinuousAt (fun w : ℂ => (t,w)) z := continuousAt_const.prodMk continuousAt_id
  filter_upwards [he.eventually (ht z (by simpa [Metric.mem_closedBall] using hz))] with w hw
  have hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E × ℂ) ⊤ (fun v : ℂ => (t,v)) w :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hw.1.comp w hh,hw.2⟩

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem overlaps_near :
    ∀ᶠ t in 𝓝 (chartAt E s s), ∀ j : m.A × m.A, ∀ z ∈ m.rows.K j,
      m.point j t z ∈ j.2.val.mid := by
  apply eventually_all.mpr
  intro j
  exact (m.rows.compact j).eventually_forall_of_forall_eventually fun _ hz =>
    j.1.val.K_near j.2.val hz

open NonlinearHodge.PaperGeometry
variable {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
include hk in
theorem incl (t : S) :
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun y : CurveFiber f t => y.val) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f t) :=
    k.fiber_isManifold_of_inverseHolomorphic t hk
  let _ : IsManifold 𝓘(ℂ,Coord 1) 1 (CurveFiber f t) :=
    IsManifold.of_le (n := ∞) (by simp)
  exact inclusion_analytic (Y := CurveFiber f t) (e := fun x => x.val)
    (k.fiberInclusion_mdifferentiableAt t hk)

/-- The actual fiber class using the charted fiber of the adapted atlas.
The value away from the neighborhood of definition plays no role. -/
def restriction (t : S) (p : Code (oxCoeff D X) U) :
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    OCode (CurveFiber f t) := by
  classical
  let _ : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  exact if h : ∀ y : CurveFiber f t, y.val ∈ U then restrictCode (incl k hk t) h p
    else unrestricted _ ⊤ 0

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem restriction_rep (t : S) (h : ∀ y : CurveFiber f t, y.val ∈ U)
    (p : Code (oxCoeff D X) U) (y z : CurveFiber f t) :
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    (restriction k hk t p).rep y z = p.rep y.val z.val := by
  simp only [restriction,dite_eq_left h]
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem realization (family : SmoothProjectiveCurves f) :
    ∀ᶠ u in 𝓝 (chartAt E s s),
      let t := (chartAt E s).symm u
      letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
      ∃ e : Equations.Cover m.rows u (CurveFiber f t),
        e.matrixOK (fun i => restriction k hk t (q i)) ∧
        e.dataOK (restriction k hk t p) (fun j => m.diff m.a j u) := by
  filter_upwards [m.param_near,m.overlaps_near,MovingDisk.inner_cover family m.covers,
      MovingDisk.K_stable m.A,(chartAt E s).open_target.eventually_mem
        ((chartAt E s).map_source (mem_chart_source E s))]
    with u hu ho hc hs ht
  let t := (chartAt E s).symm u
  let _ : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  have hu' (i : m.A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,D) ⊤ (i.val.param u) w ∧
        f (i.val.param u w) = t :=
    (hu i z hz).mono fun _ h => ⟨h.1,h.2.2.1⟩
  choose v hv' hv using fun i : m.A => MovingDisk.exists_fiber_param k hk i.val u (hu' i)
  have hi : ∀ y : CurveFiber f t, y.val ∈ U := by
    intro y
    obtain ⟨i,hi⟩ := hc y
    exact m.sub i hi.1
  have hpar (i : m.A) (y : CurveFiber f t) (hy : y.val ∈ i.val.source) :
      i.val.param u (i.val.read y.val) = y.val := by
    have h := i.val.param_read _ hy
    rw [y.property,show chartAt E s t = u from (chartAt E s).right_inv ht] at h
    exact h
  let A : m.A → Set (CurveFiber f t) := fun i => {y | y.val ∈ i.val.source}
  have H (j : m.A × m.A) (z : ℂ) (hz : z ∈ m.rows.K j) :
      (v j.1 z).val = m.point j u z := (hv j.1 z hz.1).2
  let e : Equations.Cover m.rows u (CurveFiber f t) :=
    { A := A
      op := fun i => i.val.open_source.preimage continuous_subtype_val
      param := v
      read := fun i y => i.val.read y.val
      read_hol := fun i y hy => (i.val.read_hol _ hy).comp y (incl k hk t y)
      hol := fun i z hz => (hv i z hz).1
      mem := by
        intro i z hz
        change (v i z).val ∈ i.val.source
        rw [(hv i z hz).2]
        exact (hu i z hz).self_of_nhds.2.1
      read_param := by
        intro i z hz
        rw [(hv i z hz).2]
        exact (hu i z hz).self_of_nhds.2.2.2
      param_read := by
        intro i y hy
        apply Subtype.ext
        rw [hv' i _ (by rw [hpar i y hy]; exact y.property)]
        exact hpar i y hy
      vertical := fun j z hz => (ho j z hz).2.le
      target := by
        intro j z hz
        change (v j.1 z).val ∈ j.2.val.source
        rw [H j z hz]
        exact (ho j z hz).1
      transition := by
        intro j z hz
        change j.2.val.read (m.point j u z) = j.2.val.read (v j.1 z).val
        rw [H j z hz]
      bridge := by
        intro y
        obtain ⟨j,hj⟩ := hc y
        refine ⟨j,hj.1,hj.2.trans (by norm_num),?_⟩
        intro i hy hz
        refine ⟨(i,j),rfl,rfl,hs i j _ (by simpa [Disk,Metric.mem_closedBall] using hz) ?_⟩
        rw [hpar i y hy]
        exact hj }
  have rep (p' : Code (oxCoeff D X) U) (r : m.A → X → ℂ)
      (hr : Represents p' (fun i : m.A => i.val.source) r) :
      Represents (restriction k hk t p') e.A (fun i y => r i y.val) := by
    intro i y _ hy
    rw [restriction,dite_eq_left hi]
    exact pull_ox (incl k hk t) (hr i y.val (hi y) hy)
  refine ⟨e,⟨_,fun i => rep _ _ (m.rhs i),?_⟩,⟨_,rep _ _ m.lhs,?_⟩⟩
  · intro j z hz b
    rw [m.rows_matrix]
    apply Finset.sum_congr rfl
    intro i _
    change b i * m.diff (m.b i) j u z =
      b i * (m.b i j.1 (v j.1 z).val - m.b i j.2 (v j.1 z).val)
    rw [H j z hz]
    rfl
  · intro j z hz
    change m.diff m.a j u z = m.a j.1 (v j.1 z).val - m.a j.2 (v j.1 z).val
    rw [H j z hz]
    rfl

abbrev frame (q : I → Code (oxCoeff D X) U) (t : S) :
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    (I → ℂ) →ₗ[ℂ] HolOne 1 (CurveFiber f t) :=
  letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  classMap (fun i => restriction k hk t (q i))

omit [IsManifold 𝓘(ℂ,E) 1 S] in
/-- Actual holomorphic frames and joint disk solutions over a submersion.
The initial test is entirely on the central fiber. -/
theorem solution (family : SmoothProjectiveCurves f)
    (hb : Function.Bijective (frame k hk q s)) :
    ∃ u : E → Unknown m.A (I → ℂ),
      AnalyticAt ℂ u (chartAt E s s) ∧
      AnalyticAt ℂ (fun t => (u t).2) (chartAt E s s) ∧
      (∀ i z, ‖z‖ < 1 → AnalyticAt ℂ
        (fun r : E × ℂ => eval r.2 ((u r.1).1 i)) (chartAt E s s,z)) ∧
      ∀ᶠ t in 𝓝 (chartAt E s s),
        Function.Bijective (frame k hk q ((chartAt E s).symm t)) ∧
        m.rows.Solves (m.diff m.a) t (u t) := by
  let cs : ∀ t, ChartedSpace (Coord 1) (CurveFiber f t) := fun t => k.fiberChartedSpace t
  let cm : ∀ t, IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f t) :=
    fun t => k.fiber_isManifold_of_inverseHolomorphic t hk
  let cp : ∀ t, CompactSpace (CurveFiber f t) := fun t =>
    (CompactFamilyCharts.compact_regular family t).1
  let π := (chartAt E s).symm
  let Z := fun t => CurveFiber f (π t)
  let cz : ∀ t, ChartedSpace (Coord 1) (Z t) := fun t => cs (π t)
  have hdim : ∀ᶠ t in 𝓝 (chartAt E s s), FiniteDimensional ℂ (HolOne 1 (Z t)) ∧
      Module.finrank ℂ (I → ℂ) = Module.finrank ℂ (HolOne 1 (Z t)) := by
    obtain ⟨_,_,b,_⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
    have hc : ContinuousAt π (chartAt E s s) :=
      π.continuousAt (π.map_target (mem_chart_source E s))
    have hmem : π (chartAt E s s) ∈ b.U := by
      rw [show π (chartAt E s s) = s from (chartAt E s).left_inv (mem_chart_source E s)]
      exact b.center
    filter_upwards [hc.eventually (b.openSet.eventually_mem hmem)] with t ht
    exact ⟨(curve_cohomology (C := CurveFiber f (π t))).2.2.1,
      (LinearEquiv.ofBijective _ hb).finrank_eq.trans (homeomorphic_rank (fiberTransport b ht))⟩
  have hi : Function.Injective (frame k hk q (π (chartAt E s s))) := by
    rw [show π (chartAt E s s) = s from (chartAt E s).left_inv (mem_chart_source E s)]
    exact hb.injective
  obtain ⟨u,ha,hb',hc,hd⟩ := moving_holomorphic_basis (Z := Z) (m.diff m.a)
    m.regular rfl m.data_regular
    (fun t i => restriction k hk (π t) (q i)) (fun t => restriction k hk (π t) p)
    hi hdim (m.realization k hk family)
  exact ⟨u,ha,hb',hc,hd.mono fun _ h => ⟨h.1,h.2.2⟩⟩

def coefficient (v : E → Unknown m.A (I → ℂ)) (i : I) (t : S) :=
  (v (chartAt E s t)).2 i

def localValue (v : E → Unknown m.A (I → ℂ)) (i : m.A) (x : X) :=
  eval (i.val.read x) ((v (chartAt E s (f x))).1 i)

def liftValue (v : E → Unknown m.A (I → ℂ)) (i : m.A) :=
  mix (m.a i) (fun j => m.b j i) (fun j => m.coefficient v j ∘ f)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
    [IsManifold 𝓘(ℂ,E) 1 S] in
theorem row_at (v : E → Unknown m.A (I → ℂ)) {x : X}
    (hs : m.rows.Solves (m.diff m.a) (chartAt E s (f x)) (v (chartAt E s (f x))))
    (i j : m.A) (hi : x ∈ i.val.source) (hz : i.val.read x ∈ i.val.K j.val) :
    m.localValue v i x - m.localValue v j x = m.liftValue v i x - m.liftValue v j x := by
  let t := chartAt E s (f x)
  have h := hs.2 (i,j) (i.val.read x) hz
  rw [Rows.value,m.rows_matrix] at h
  change eval (i.val.read x) ((v t).1 i) -
      (eval (j.val.read (m.point (i,j) t (i.val.read x))) ((v t).1 j) +
        ∑ l, (v t).2 l * m.diff (m.b l) (i,j) t (i.val.read x)) =
    m.diff m.a (i,j) t (i.val.read x) at h
  have he : m.point (i,j) t (i.val.read x) = x := i.val.param_read _ hi
  simp only [diff,he,mul_sub,Finset.sum_sub_distrib] at h
  simp only [localValue,liftValue,mix_apply,Function.comp_apply,coefficient]
  dsimp [t] at h
  linear_combination h

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
    [IsManifold 𝓘(ℂ,E) 1 S] in
theorem overlaps_on_total (v : E → Unknown m.A (I → ℂ)) {t : S}
    (hs : m.rows.Solves (m.diff m.a) (chartAt E s t) (v (chartAt E s t)))
    (hc : ∀ y : CurveFiber f t, ∃ i : m.A, y.val ∈ i.val.inner)
    (hK : ∀ i j : m.A, ∀ z ∈ Disk,
      i.val.param (chartAt E s t) z ∈ j.val.inner → z ∈ i.val.K j.val)
    (x : X) (hx : f x = t) (i j : m.A) (hi : x ∈ i.val.mid) (hj : x ∈ j.val.mid) :
    m.localValue v i x - m.localValue v j x = m.liftValue v i x - m.liftValue v j x := by
  subst t
  obtain ⟨l,hl⟩ := hc ⟨x,rfl⟩
  have H (a : m.A) (ha : x ∈ a.val.mid) :
      m.localValue v a x - m.localValue v l x = m.liftValue v a x - m.liftValue v l x := by
    have hz : a.val.read x ∈ Disk := by simpa [Disk,Metric.mem_closedBall] using ha.2.le
    apply m.row_at v hs a l ha.1
    apply hK a l _ hz
    rw [a.val.param_read x ha.1]
    exact hl
  simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) (H i hi) (H j hj)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
    [FiniteDimensional ℂ D] in
theorem localValue_hol (v : E → Unknown m.A (I → ℂ))
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (i : m.A) (x : X) (hx : x ∈ i.val.mid)
    (hv : DifferentiableAt ℂ v (chartAt E s (f x))) :
    MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) (m.localValue v i) x := by
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (chartAt E s) (f x) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E s).open_source.mem_nhds (i.val.base _ hx.1))
  have hp := (hc.mdifferentiableAt (by simp)).comp x ((hf x).mdifferentiableAt (by simp))
  have hh : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,DiskAlgebra →L[ℂ] ℂ) eval (i.val.read x) :=
    mdifferentiableAt_iff_differentiableAt.mpr (eval_hol hx.2)
  have he := hh.comp x
    ((i.val.read_hol x hx.1).mdifferentiableAt (by simp))
  exact he.clm_apply (((Rows.coord (B := I → ℂ) i).differentiableAt.comp _
    hv).mdifferentiableAt.comp x hp)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X]
    [FiniteDimensional ℂ D] in
theorem coefficient_hol (v : E → Unknown m.A (I → ℂ)) (i : I) (t : S)
    (ht : t ∈ (chartAt E s).source) (hv : DifferentiableAt ℂ v (chartAt E s t)) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) (m.coefficient v i) t := by
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (chartAt E s) t :=
    contMDiffOn_chart.contMDiffAt ((chartAt E s).open_source.mem_nhds ht)
  have hd : DifferentiableAt ℂ (fun u => (v u).2 i) (chartAt E s t) :=
    (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).differentiableAt.comp _ hv.snd
  exact hd.mdifferentiableAt.comp t (hc.mdifferentiableAt (by simp))

end MovingData
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
