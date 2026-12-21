import NonlinearBKNMorphism.Geometry.ClassicalBundles.GroupHolPair
import NonlinearBKNMorphism.Geometry.KahlerFibrations.GeneralExponentialChart
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Exponential coordinates for arbitrary complex principal bundles

A principal bundle comes with holomorphic multiplication. The
exponential theorem supplies a normalized chart in which radial
lines are one-parameter subgroups. We change from the fixed identity
chart to that chart before differentiating the horizontal and Higgs
coefficients.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
local notation "C" => 𝓘(ℂ,G.model)



include D in
/-- The complex Lie group structure follows from the principal bundle laws. -/
theorem principalLieGroup : LieGroup C ∞ G.carrier := by
  refine {
    toIsManifold := inferInstance
    contMDiff_mul := ?_
    contMDiff_inv := holomorphic_smooth D.holInv }
  let _ : ChartedSpace (G.model × G.model) (G.carrier × G.carrier) :=
    prodChartedSpace G.model G.carrier G.model G.carrier
  have hm := D.holMul
  rw [← modelWithCornersSelf_prod] at hm ⊢
  have : IsManifold 𝓘(ℂ,G.model × G.model) 1 (G.carrier × G.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G.carrier G.carrier
  exact holomorphic_smooth hm

structure Exponential (G : ComplexManifold.{u}) [Group G.carrier] where
  e : OpenPartialHomeomorph G.model G.carrier
  mem : 0 ∈ e.source
  zero : e 0 = 1
  velocity : ∀ v : G.model, mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) e 0 v = v
  hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) e
  inv : ∀ᶠ y in 𝓝 (1 : G.carrier), MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) e.symm y
  add : ∀ (a : G.model) (r t : ℂ), e ((r + t) • a) = e (r • a) * e (t • a)

def exponential : Exponential G := by
  let _ := principalLieGroup D
  have h : Nonempty (Exponential G) := by
    obtain ⟨c,hc,hd,hi,ha⟩ := ComplexFiberBundle.Algebra.LieGroups.generalExponentialChart
      G.model G.carrier
    exact ⟨⟨c.exp,c.zero_mem,c.exp_zero,hc,hd,hi,ha⟩⟩
  exact h.some

namespace Exponential
variable (q : Exponential G)

def product (z : G.model × G.model) := q.e.symm (q.e z.1 * q.e z.2)

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem one_mem : 1 ∈ q.e.target := q.zero ▸ q.e.map_source q.mem

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem log_one : q.e.symm 1 = 0 := by
  rw [← q.zero,q.e.left_inv q.mem]


variable (hm : HolomorphicAction G G)

include hm in
theorem product_smooth : ContDiffAt ℂ 2 q.product (0,0) := by
  let f := fun p : G.model × G.model => q.e p.1 * q.e p.2
  have hf : MDifferentiable 𝓘(ℂ,G.model × G.model) C f := by
    intro p
    have h₁ : MDifferentiableAt 𝓘(ℂ,G.model × G.model) C Prod.fst p :=
      differentiableAt_fst.mdifferentiableAt
    have h₂ : MDifferentiableAt 𝓘(ℂ,G.model × G.model) C Prod.snd p :=
      differentiableAt_snd.mdifferentiableAt
    exact (hm _).comp p (((q.hol _).comp p h₁).prodMk ((q.hol _).comp p h₂))
  have ht : Tendsto f (𝓝 (0,0)) (𝓝 1) := by
    simpa only [show f (0,0) = 1 by simp [f,q.zero]] using hf.continuous.tendsto (0,0)
  obtain ⟨V,hV,ho,h₀⟩ := mem_nhds_iff.mp (ht.eventually q.inv)
  have hd : DifferentiableOn ℂ q.product V := by
    intro p hp
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((hV hp).comp p (hf p))).differentiableWithinAt
  let _ := FiniteDimensional.completeSpace ℂ G.model
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho hd _ h₀).contDiffAt

/-- The actual multiplication law in exponential coordinates. -/
def frame : ExpChart G.model where
  mul := q.product
  smooth := q.product_smooth hm
  left := by
    filter_upwards [q.e.open_source.eventually_mem q.mem] with z hz
    change q.e.symm (q.e 0 * q.e z) = z
    rw [q.zero,one_mul,q.e.left_inv hz]
  right := by
    filter_upwards [q.e.open_source.eventually_mem q.mem] with z hz
    change q.e.symm (q.e z * q.e 0) = z
    rw [q.zero,mul_one,q.e.left_inv hz]
  line := by
    intro a
    have ht : Tendsto (fun t : ℂ => t • a) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℂ => t • a) from
        continuous_id.smul continuous_const).tendsto 0
    filter_upwards [ht.eventually (q.e.open_source.eventually_mem q.mem)] with t ht'
    have hu : Tendsto (fun r : ℂ => (r+t) • a) (𝓝 0) (𝓝 (t • a)) := by
      simpa using (show Continuous (fun r : ℂ => (r+t) • a) from
        (continuous_id.add continuous_const).smul continuous_const).tendsto 0
    filter_upwards [hu.eventually (q.e.open_source.eventually_mem ht')] with r hr
    change q.e.symm (q.e (r • a) * q.e (t • a)) = _
    rw [← q.add,q.e.left_inv hr]


/-- Coordinate changes from the exponential chart to the original
centered chart and back. -/
def original (z : G.model) := encode G 1 (q.e z)
def logarithm (z : G.model) := q.e.symm (decode G 1 z)

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem original_zero : q.original 0 = 0 := by
  simp [original,q.zero,encode]

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem original_velocity :
    HasFDerivAt q.original (ContinuousLinearMap.id ℂ G.model) 0 := by
  let c := chartAt G.model (1 : G.carrier)
  have hm : HasMFDerivAt C C c (1 : G.carrier) (ContinuousLinearMap.id ℂ G.model) := by
    refine ⟨c.continuousAt (mem_chart_source _ _),?_⟩
    have hd : HasFDerivAt (fun z => c (c.symm z)) (ContinuousLinearMap.id ℂ G.model) (c 1) := by
      refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))] with y hy
      exact c.right_inv hy
    exact hd.hasFDerivWithinAt
  have he : HasMFDerivAt C C c (q.e 0) (ContinuousLinearMap.id ℂ G.model) := by
    rw [q.zero]
    exact hm
  have h : HasFDerivAt (fun z => c (q.e z)) (ContinuousLinearMap.id ℂ G.model) 0 := by
    have hq := (q.hol 0).hasMFDerivAt
    have hz : mfderiv C C q.e 0 = ContinuousLinearMap.id ℂ G.model :=
      ContinuousLinearMap.ext q.velocity
    rw [hz] at hq
    exact (he.comp 0 hq).hasFDerivAt
  exact h.sub_const (c 1)

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem in_original : ∀ᶠ z in 𝓝 0, q.e z ∈ (chartAt G.model (1 : G.carrier)).source :=
  (q.hol 0).continuousAt.eventually ((chartAt G.model (1 : G.carrier)).open_source.eventually_mem
    (by rw [q.zero]; exact mem_chart_source _ _))

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem original_mem : ∀ᶠ z in 𝓝 0, q.original z ∈ centeredTarget G 1 := by
  have h : Tendsto q.original (𝓝 0) (𝓝 0) := by
    simpa only [q.original_zero] using q.original_velocity.continuousAt.tendsto
  exact h.eventually ((centeredTarget_open G 1).eventually_mem (zero_mem_centeredTarget G 1))

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem logarithm_diff :
    ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ q.logarithm (q.original z) := by
  filter_upwards [q.original_mem,q.in_original,
    (q.hol 0).continuousAt.eventually (show ∀ᶠ g in 𝓝 (q.e 0),
      MDifferentiableAt C C q.e.symm g by rw [q.zero]; exact q.inv)] with z hz hu h
  have hm : MDifferentiableAt C C (decode G 1) (q.original z) :=
    (identityPatch G).hol_back hz
  have hi : MDifferentiableAt C C q.e.symm (decode G 1 (q.original z)) := by
    rw [original,decode_encode G hu]
    exact h
  exact mdifferentiableAt_iff_differentiableAt.mp (hi.comp _ hm)


omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
include hm in
theorem product_germ : ∀ᶠ z in 𝓝 0, ∀ᶠ t in 𝓝 0,
    q.logarithm (localAction G G 1 (q.original t,q.original z)) = q.product (t,z) := by
  filter_upwards [q.in_original] with z hz
  have hd : ContinuousAt (fun t => q.e t * q.e z) 0 := by
    exact ((hm (q.e 0,q.e z)).continuousAt.comp (f := fun t => (q.e t,q.e z))
      ((q.hol 0).continuousAt.prodMk continuousAt_const))
  have hh : q.e 0 * q.e z ∈ (chartAt G.model (1 : G.carrier)).source := by
    rwa [q.zero,one_mul]
  filter_upwards [q.in_original,hd.eventually
    ((chartAt G.model (1 : G.carrier)).open_source.eventually_mem hh)] with t ht hu
  change q.e.symm (decode G 1 (encode G 1
    (decode G 1 (encode G 1 (q.e t)) * decode G 1 (encode G 1 (q.e z))))) = _
  rw [decode_encode G ht,decode_encode G hz,decode_encode G hu]
  rfl


/-- Transport a coefficient using the differential of the actual
change of coordinates on the fibre. -/
def transport (f : G.model → G.model) (z : G.model) : G.model :=
  fderiv ℂ q.logarithm (q.original z) (f (q.original z))

theorem field (a : G.model) :
    q.transport (fun y => fundamental (localAction G G 1) y a) =ᶠ[𝓝 0]
      invariant (q.frame hm) a := by
  have hr : ∀ᶠ t in 𝓝 ((0 : G.model), (0 : G.model)),
      ContDiffAt ℂ 2 q.product t := (q.product_smooth hm).eventually (by simp)
  have hz : Tendsto (fun z : G.model => ((0 : G.model),z)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [q.original_mem,q.product_germ hm,q.logarithm_diff,hz.eventually hr]
    with z hu he hf hd
  let F := fun w => localAction G G 1 (w,q.original z)
  have h₀ : F (q.original 0) = q.original z := by
    rw [q.original_zero]
    change encode G 1 (decode G 1 0 * decode G 1 (q.original z)) = _
    rw [decode_zero,one_mul,encode_decode G hu]
  have h₁ := (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).prodMk (hasFDerivAt_const (q.original z) 0)
  have hF := (actionNear G G hm 1 (q.original z) hu).self_of_nhds.hasFDerivAt.comp
    (f := fun w => (w,q.original z)) 0 h₁
  have hF' := (show HasFDerivAt F _ (0 : G.model) from hF)
  have hF'' : HasFDerivAt F ((fderiv ℂ (localAction G G 1) (0,q.original z)).comp
      ((ContinuousLinearMap.id ℂ G.model).prod (0 : G.model →L[ℂ] G.model))) (q.original 0) := by
    rw [q.original_zero]
    exact hF'
  have hlog := hf.hasFDerivAt
  have hL : HasFDerivAt q.logarithm (fderiv ℂ q.logarithm (q.original z)) (F (q.original 0)) :=
    by rw [h₀]; exact hlog
  have hA := (hL.comp _ hF'').comp 0 q.original_velocity
  have h₂ := (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).prodMk (hasFDerivAt_const z 0)
  have hB := (hd.differentiableAt (by simp)).hasFDerivAt.comp (f := fun w => (w,z)) 0 h₂
  exact DFunLike.congr_fun (hA.unique (hB.congr_of_eventuallyEq he)) a


omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem transport_congr {f g : G.model → G.model} (h : f =ᶠ[𝓝 0] g) :
    q.transport f =ᶠ[𝓝 0] q.transport g := by
  have ht : Tendsto q.original (𝓝 0) (𝓝 0) := by
    simpa only [q.original_zero] using q.original_velocity.continuousAt.tendsto
  exact (ht.eventually h).mono fun z hz =>
    congrArg (fderiv ℂ q.logarithm (q.original z)) hz

end Exponential

/-- The local Lie bracket defined by actual multiplication in the
normalized exponential coordinates of the structure group. -/
def exponentialFrame : ExpChart G.model := (exponential D).frame D.holMul

variable (A : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

def expCoefficient (p : Bool) (v : S.model) : G.model → G.model :=
  (exponential D).transport (inducedCoefficient D A s i p v)

def expHiggs (a : G.model) : G.model → G.model :=
  (exponential D).transport (translatedField D s i a)

theorem expCoefficient_germ (p : Bool) (v : S.model) :
    expCoefficient D A s i p v =ᶠ[𝓝 0]
      horizontal (exponentialFrame D) (formCoefficient D A s i p v) := by
  let q := exponential D
  let a := formCoefficient D A s i p v
  have h := q.transport_congr (coefficient_tau D A s i p v)
  have he := q.field D.holMul a
  rw [horizontal_eq]
  refine h.trans (he.mono ?_)
  intro z hz
  change (fderiv ℂ q.logarithm (q.original z))
    (-fundamental (localAction G G 1) (q.original z) a) = -invariant (q.frame D.holMul) a z
  rw [map_neg]
  exact congrArg Neg.neg hz

theorem expHiggs_germ (a : G.model) :
    expHiggs D s i a =ᶠ[𝓝 0] invariant (exponentialFrame D) a := by
  have he : translatedField D s i a =ᶠ[𝓝 0] fun y => fundamental (localAction G G 1) y a := by
    filter_upwards [(centeredTarget_open G 1).eventually_mem (zero_mem_centeredTarget G 1)]
      with z hz
    have hd := (actionNear G G D.holMul 1 z hz).self_of_nhds
    have h := (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).prodMk (hasFDerivAt_const z 0)
    have d : HasFDerivAt (fun r => localAction G G 1 (r,z)) _ 0 :=
      hd.hasFDerivAt.comp (f := fun r => (r,z)) 0 h
    unfold translatedField
    rw [fiberQ_eq, d.fderiv]
    rfl
  exact ((exponential D).transport_congr he).trans ((exponential D).field D.holMul a)

/-- Lemma 2.36 in the exponential chart of any complex structure group. -/
theorem exponential_pullback (p : Bool) (v : S.model) (W : S.model → G.model) :
    pullbackD p 0 (fun y => expCoefficient D A s i p v y.2)
      (fun _ => 0) v W 0 =
      delta p W 0 v + (2 : ℂ)⁻¹ • bracket (exponentialFrame D)
        (formCoefficient D A s i p v) (W 0) := by
  simp only [pullbackD, verticalD, Pi.zero_apply, zero_apply, add_zero]
  rw [(expCoefficient_germ D A s i p v).fderiv_eq,horizontal_derivative,sub_neg_eq_add]

/-- Lemma 2.37 for a right-invariant Higgs field in the same coordinates. -/
theorem exponential_linearHiggs (a b : G.model) :
    linearHiggs 0 (fun y : S.model × G.model => expHiggs D s i a y.2)
      (fun _ => 0) 0 b =
        (2 : ℂ)⁻¹ • bracket (exponentialFrame D) a b := by
  simp only [linearHiggs_apply, verticalD, Pi.zero_apply, zero_apply, add_zero]
  rw [(expHiggs_germ D s i a).fderiv_eq,derivative_invariant]

end NonlinearBKNMorphism.ClassicalBundles.Principal
