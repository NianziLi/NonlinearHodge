import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHorizontalAtlases
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian

/-!
The line bundle of a horizontal atlas. Its fiber over y has a
distinguished coordinate corresponding to the chart indexed by y.
The auxiliary pointwise bases can be discontinuous. Only the ratios
of horizontal frames enter the holomorphic vector bundle topology.
-/
noncomputable section
open Filter Set Topology Bundle
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FrameCover
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {Y : Type*} [TopologicalSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ,F) ∞ Y]

private lemma sub_value (x y : UnitsA) : value (x-y) = value x / value y := by
  change ((x.toMul / y.toMul : ℂˣ) : ℂ) = _
  simp [value]

private lemma add_value (x y : UnitsA) : value (x+y) = value x * value y := rfl

def ratio (A : FrameCover Y) (i j y : Y) : ℂ := value (A.weight i y - A.weight j y)

def coeff (A : FrameCover Y) (i y : Y) (v : ℂ) : ℂ := v / value (A.weight i y)

lemma change_coeff (A : FrameCover Y) (i j y : Y) (v : ℂ) :
    A.coeff j y v = A.ratio i j y * A.coeff i y v := by
  rw [ratio,sub_value,coeff,coeff]
  field_simp [value_ne]

lemma ratio_comp (A : FrameCover Y) (i j k y : Y) :
    A.ratio j k y * A.ratio i j y = A.ratio i k y := by
  unfold ratio
  rw [← add_value,show A.weight j y - A.weight k y + (A.weight i y - A.weight j y) =
      A.weight i y - A.weight k y by abel]

/-- The native vector bundle topology uses only continuous transitions. -/
def regular (A : FrameCover Y) : Prop :=
  ∀ i j, ContinuousOn (A.ratio i j) (A.U i ∩ A.U j)

def line (A : FrameCover Y) (ha : A.regular) : VectorBundleCore ℂ Y ℂ Y where
  baseSet := A.U
  isOpen_baseSet := A.openU
  indexAt := id
  mem_baseSet_at := A.mem
  coordChange i j y := A.ratio i j y • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i y _ v := by
    change A.ratio i i y * v = v
    rw [ratio,sub_self,show value 0 = 1 from rfl,one_mul]
  continuousOn_coordChange i j := (ha i j).smul continuousOn_const
  coordChange_comp i j k y _ v := by
    change A.ratio j k y * (A.ratio i j y * v) = A.ratio i k y * v
    rw [← mul_assoc,ratio_comp]

/-- Entering the total space in the auxiliary pointwise basis. -/
def point (A : FrameCover Y) (ha : A.regular) (y : Y) (v : ℂ) : (A.line ha).TotalSpace :=
  ⟨y,A.coeff y y v⟩

lemma local_point (A : FrameCover Y) (ha : A.regular) (y i : Y) (v : ℂ) :
    (A.line ha).localTriv i (A.point ha y v) = (y,A.coeff i y v) := by
  exact Prod.ext rfl (A.change_coeff y i y v).symm

def holTransitions (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  ∀ i j, ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,ℂ) ∞ (A.ratio i j) (A.U i ∩ A.U j)

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem holTransitions.reg {A : FrameCover Y} (h : A.holTransitions F) : A.regular :=
  fun i j => (h i j).continuousOn

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem holTransitions.line_smooth {A : FrameCover Y} (h : A.holTransitions F) :
    (A.line h.reg).IsContMDiff 𝓘(ℂ,F) ∞ := by
  constructor
  intro i j x hx
  exact (h i j x hx).smul (contMDiffWithinAt_const (c := ContinuousLinearMap.id ℂ ℂ))

def HolomorphicLine (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  ∃ ha : A.regular,
    let Z := A.line ha
    Z.IsContMDiff 𝓘(ℂ,F) ∞ ∧
    ContMDiffVectorBundle ∞ ℂ Z.Fiber 𝓘(ℂ,F) ∧
    IsManifold ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ∞ Z.TotalSpace ∧
    (∀ y, Module.finrank ℂ (Z.Fiber y) = 1) ∧
    (∀ i, (Z.localTriv i).baseSet = A.U i ∧ (Z.localTriv i).IsLinear ℂ) ∧
    (∀ y i v, Z.localTriv i (A.point ha y v) = (y,A.coeff i y v)) ∧
    (∀ i j y, y ∈ A.U i → y ∈ A.U j → ∀ v : ℂ,
      (Z.localTriv i).coordChangeL ℂ (Z.localTriv j) y v = A.ratio i j y * v)

theorem holTransitions.realize {A : FrameCover Y} (h : A.holTransitions F) :
    A.HolomorphicLine F := by
  let := h.line_smooth
  refine ⟨h.reg,h.line_smooth,inferInstance,inferInstance,?_,?_,A.local_point h.reg,?_⟩
  · intro y
    exact Module.finrank_self ℂ
  · intro i
    exact ⟨rfl,inferInstance⟩
  · intro i j y hi hj v
    exact (A.line h.reg).localTriv_coordChange_eq i j ⟨hi,hj⟩ v

variable (F)

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem absoluteTransitions (A : FrameCover Y) (ha : A.absolute) :
    A.holTransitions F := by
  intro i j y hy
  have e : A.ratio i j =ᶠ[𝓝 y] (fun _ => A.ratio i j y) :=
    (ha i j y hy.1 hy.2).mono fun z hz => congrArg value hz
  exact (contMDiffAt_const.congr_of_eventuallyEq e).contMDiffWithinAt

theorem relativeTransitions [FiniteDimensional ℂ F] (A : FrameCover Y)
    {p : Y → E} {B : Set E} (ha : A.relativeOn p B)
    (hp : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) p) (hc : ∀ y, p y ∈ B) :
    A.holTransitions F := by
  intro i j y hy
  let c := chartAt F y
  let U := c.target ∩ c.symm ⁻¹' (A.U i ∩ A.U j)
  have ho : IsOpen U := c.isOpen_inter_preimage_symm ((A.openU i).inter (A.openU j))
  have hm : c y ∈ U := by
    refine ⟨c.map_source (mem_chart_source F y),?_⟩
    rw [mem_preimage,c.left_inv (mem_chart_source F y)]
    exact hy
  have hd : DifferentiableOn ℂ (A.ratio i j ∘ c.symm) U := by
    intro z hz
    obtain ⟨u,du,hu⟩ := ha i j _ (hc (c.symm z)) hz.2.1 hz.2.2
    have dc := (mdifferentiable_chart (I:=𝓘(ℂ,F)) y).mdifferentiableAt_symm hz.1
    have dp := mdifferentiableAt_iff_differentiableAt.mp ((hp _).comp z dc)
    apply DifferentiableAt.differentiableWithinAt
    apply (du.comp z dp).congr_of_eventuallyEq
    exact (dc.continuousAt.eventually hu).mono fun _ e => congrArg value e
  let := NormedSpace.restrictScalars ℝ ℂ F
  have he := (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    ho hd).contDiffAt (ho.mem_nhds hm)
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source]
  exact (contMDiffAt_iff_contDiffAt.mpr he).contMDiffWithinAt

def coordinate (A : FrameCover Y) (i : Y) (s : Y → ℂ) : Y → ℂ :=
  fun y => A.coeff i y (s y)

/-- The connection in a horizontal frame acts by ordinary differentiation. -/
def covariant (A : FrameCover Y) (i : Y) (s : Y → ℂ) (y : Y) :
    TangentSpace 𝓘(ℂ,F) y →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (A.coordinate i s) y

variable {F}

def Leibniz (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  ∀ i y (s u : Y → ℂ), MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) u y →
    MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (A.coordinate i s) y →
    A.covariant F i (u*s) y = u y • A.covariant F i s y +
      A.coordinate i s y • (show TangentSpace 𝓘(ℂ,F) y →L[ℂ] ℂ from
        mfderiv 𝓘(ℂ,F) 𝓘(ℂ,ℂ) u y)

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem leibniz (A : FrameCover Y) : A.Leibniz F := by
  intro i y s u hu hs
  have e : A.coordinate i (u*s) = u * A.coordinate i s := by
    ext x
    simp only [coordinate,coeff,Pi.mul_apply,mul_div_assoc]
  unfold covariant
  rw [e]
  exact (hu.hasMFDerivAt.mul hs.hasMFDerivAt).mfderiv

def Horizontal (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  ∀ i y, A.covariant F i (fun z => value (A.weight i z)) y = 0

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem frame_horizontal (A : FrameCover Y) : A.Horizontal F := by
  intro i y
  have e : A.coordinate i (fun z => value (A.weight i z)) = fun _ => 1 := by
    ext x
    exact div_self (value_ne _)
  unfold covariant
  rw [e,mfderiv_const]
  rfl

def Descent (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  ∀ i j y, y ∈ A.U i → y ∈ A.U j → ∀ s,
    MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (A.coordinate i s) y →
    A.covariant F j s y = A.ratio i j y • A.covariant F i s y

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem covariant_change (A : FrameCover Y) (ha : A.absolute) : A.Descent F := by
  intro i j y hi hj s hs
  have e : A.coordinate j s =ᶠ[𝓝 y] A.ratio i j y • A.coordinate i s := by
    filter_upwards [ha i j y hi hj] with z hz
    change A.coeff j z (s z) = A.ratio i j y * A.coeff i z (s z)
    rw [A.change_coeff i,ratio,hz]
    rfl
  unfold covariant
  rw [e.mfderiv_eq]
  exact (hs.hasMFDerivAt.const_smul (A.ratio i j y)).mfderiv

def VerticalDescent (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] (p : Y → E) : Prop :=
  ∀ i j y, y ∈ A.U i → y ∈ A.U j → ∀ s,
    MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (A.coordinate i s) y →
    ∀ v, mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) p y v = 0 →
      A.covariant F j s y v = A.ratio i j y * A.covariant F i s y v

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem vertical_change (A : FrameCover Y) {p : Y → E} {B : Set E}
    (ha : A.relativeOn p B) (hp : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) p)
    (hc : ∀ y, p y ∈ B) : A.VerticalDescent F p := by
  intro i j y hi hj s hs v hv
  obtain ⟨u,du,hu⟩ := ha i j y (hc y) hi hj
  let r : E → ℂ := fun t => value (u t)
  have hr : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) r (p y) :=
    mdifferentiableAt_iff_differentiableAt.mpr du
  have e : A.coordinate j s =ᶠ[𝓝 y] (r ∘ p) * A.coordinate i s := by
    filter_upwards [hu] with z hz
    change A.coeff j z (s z) = r (p z) * A.coeff i z (s z)
    rw [A.change_coeff i,ratio,hz]
  have d := ((hr.comp y (hp y)).hasMFDerivAt.mul hs.hasMFDerivAt).mfderiv
  let b : TangentSpace 𝓘(ℂ,F) y →L[ℂ] ℂ := mfderiv 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (r ∘ p) y
  have db : b v = 0 := by
    have hb := DFunLike.congr_fun (mfderiv_comp y hr (hp y)) v
    rw [ContinuousLinearMap.comp_apply,hv,map_zero] at hb
    exact hb
  have hh : A.covariant F j s y =
      r (p y) • A.covariant F i s y + A.coordinate i s y • b := by
    unfold covariant
    rw [e.mfderiv_eq]
    exact d
  rw [hh,add_apply,smul_apply,smul_apply,db,smul_zero,add_zero,ratio,hu.self_of_nhds]
  rfl

/-- The chart coefficient of a multiplication in arbitrary pointwise bases. -/
def multiplier (A C : FrameCover Y) (m : Y → UnitsA) (i j y : Y) : ℂ :=
  value (m y + A.weight i y - C.weight j y)

def act (A C : FrameCover Y) (ha : A.regular) (hc : C.regular) (m : Y → UnitsA)
    (x : (A.line ha).TotalSpace) : (C.line hc).TotalSpace :=
  ⟨x.proj,A.multiplier C m x.proj x.proj x.proj * (show ℂ from x.snd)⟩

theorem point_act (A C : FrameCover Y) (ha : A.regular) (hc : C.regular)
    (m : Y → UnitsA) (y : Y) (v : ℂ) :
    A.act C ha hc m (A.point ha y v) = C.point hc y (value (m y) * v) := by
  have he : A.multiplier C m y y y * A.coeff y y v = C.coeff y y (value (m y) * v) := by
    rw [multiplier,sub_value,add_value,coeff,coeff]
    field_simp [value_ne]
  exact congrArg (fun z : ℂ => (⟨y,z⟩ : (C.line hc).TotalSpace)) he

theorem inverse_act (A C : FrameCover Y) (ha : A.regular) (hc : C.regular)
    (m : Y → UnitsA) (x : (A.line ha).TotalSpace) :
    C.act A hc ha (-m) (A.act C ha hc m x) = x := by
  rcases x with ⟨y,v⟩
  have he : C.multiplier A (-m) y y y * (A.multiplier C m y y y * (show ℂ from v)) = (show ℂ from v) := by
    rw [← mul_assoc,multiplier,multiplier,← add_value,Pi.neg_apply,
      show -m y + C.weight y y - A.weight y y + (m y + A.weight y y - C.weight y y) = 0
        by abel,show value 0 = 1 from rfl,one_mul]
  exact congrArg (fun z : ℂ => (⟨y,z⟩ : (A.line ha).TotalSpace)) he

theorem parallel.inverse {A C : FrameCover Y} {m : Y → UnitsA} (hm : A.parallel C m) :
    C.parallel A (-m) := by
  intro i j y hi hj
  filter_upwards [hm j i y hj hi] with z hz
  simp only [Pi.neg_apply]
  calc
    _ = -(m z + A.weight j z - C.weight i z) := by abel
    _ = _ := by rw [hz]; abel

theorem act_chart (A C : FrameCover Y) (ha : A.regular) (hc : C.regular)
    (m : Y → UnitsA) (i j : Y) (x : (A.line ha).TotalSpace) :
    ((C.line hc).localTriv j (A.act C ha hc m x)).2 =
      A.multiplier C m i j x.proj * ((A.line ha).localTriv i x).2 := by
  let y := x.proj
  change C.ratio y j y * (A.multiplier C m y y y * (show ℂ from x.snd)) =
    A.multiplier C m i j y * (A.ratio y i y * (show ℂ from x.snd))
  rw [← mul_assoc,← mul_assoc,ratio,ratio,multiplier,multiplier,← add_value,← add_value]
  congr 2
  abel

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem act_holomorphic {A C : FrameCover Y} (ha : A.holTransitions F)
    (hc : C.holTransitions F) {m : Y → UnitsA} (hm : A.parallel C m) :
    ContMDiff ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ∞
      (A.act C ha.reg hc.reg m) := by
  let := ha.line_smooth
  let := hc.line_smooth
  intro x
  let Z := A.line ha.reg
  let W := C.line hc.reg
  let y := x.proj
  let f := A.act C ha.reg hc.reg m
  have hp : ContMDiffAt ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) 𝓘(ℂ,F) ∞ Z.proj x :=
    Bundle.contMDiffAt_proj _
  have hd : ContMDiffAt ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) 𝓘(ℂ,ℂ) ∞
      (fun z => (Z.localTriv y z).2) x :=
    (Bundle.contMDiffAt_totalSpace_iff.mp
      (contMDiffAt_id (I:=((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ))) (x:=x))).2
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hp,?_⟩
  change ContMDiffAt _ _ ∞ (fun z => (W.localTriv y (f z)).2) x
  let g : ℂ →L[ℂ] ℂ := A.multiplier C m y y y • ContinuousLinearMap.id ℂ ℂ
  apply ((g.contMDiff _).comp x hd).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (hm y y y (A.mem _) (C.mem _))] with z hz
  exact (act_chart A C ha.reg hc.reg m y y z).trans
    (congrArg (fun a => value a * (Z.localTriv y z).2) hz)

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem act_covariant {A C : FrameCover Y} {m : Y → UnitsA} (hm : A.parallel C m)
    {i j y : Y} (hi : y ∈ A.U i) (hj : y ∈ C.U j) {s : Y → ℂ}
    (hs : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (A.coordinate i s) y) :
    C.covariant F j (fun z => value (m z) * s z) y =
      A.multiplier C m i j y • A.covariant F i s y := by
  have e : C.coordinate j (fun z => value (m z) * s z) =ᶠ[𝓝 y]
      A.multiplier C m i j y • A.coordinate i s := by
    filter_upwards [hm i j y hi hj] with z hz
    change C.coeff j z (value (m z) * s z) = A.multiplier C m i j y * A.coeff i z (s z)
    rw [multiplier,← hz,sub_value,add_value,coeff,coeff]
    field_simp [value_ne]
  unfold covariant
  rw [e.mfderiv_eq]
  exact (hs.hasMFDerivAt.const_smul (A.multiplier C m i j y)).mfderiv

/-- All pointwise multiplications with locally constant coefficients
in the two atlases give holomorphic bundle isomorphisms preserving d. -/
def ParallelMaps (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  ∀ (C : FrameCover Y) (m : Y → UnitsA), C.holTransitions F → A.parallel C m →
  ∃ (ha : A.regular) (hc : C.regular),
    let f := A.act C ha hc m
    let g := C.act A hc ha (-m)
    Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    ContMDiff ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ∞ f ∧
    ContMDiff ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ((𝓘(ℂ,F)).prod 𝓘(ℂ,ℂ)) ∞ g ∧
    (∀ y v, f (A.point ha y v) = C.point hc y (value (m y) * v)) ∧
    (∀ i j y, y ∈ A.U i → y ∈ C.U j → ∀ s,
      MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (A.coordinate i s) y →
        C.covariant F j (fun z => value (m z) * s z) y =
          A.multiplier C m i j y • A.covariant F i s y)

omit [IsManifold 𝓘(ℂ,F) ∞ Y] in
theorem holTransitions.parallelMaps {A : FrameCover Y} (ha : A.holTransitions F) :
    A.ParallelMaps F := by
  intro C m hc hm
  refine ⟨ha.reg,hc.reg,inverse_act A C _ _ m,?_,act_holomorphic ha hc hm,
    act_holomorphic hc ha hm.inverse,point_act A C _ _ m,fun _ _ _ hi hj _ hs =>
      act_covariant hm hi hj hs⟩
  intro x
  simpa only [neg_neg] using inverse_act C A hc.reg ha.reg (-m) x

def FlatRealization (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] : Prop :=
  A.holTransitions F ∧ A.HolomorphicLine F ∧ A.Leibniz F ∧ A.Horizontal F ∧
    A.Descent F ∧ A.ParallelMaps F

def RelativeRealization (A : FrameCover Y) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F Y] (p : Y → E) : Prop :=
  A.holTransitions F ∧ A.HolomorphicLine F ∧ A.Leibniz F ∧ A.Horizontal F ∧
    A.VerticalDescent F p ∧ A.ParallelMaps F

variable (F)

theorem realizeAbsolute (A : FrameCover Y) (ha : A.absolute) : A.FlatRealization F := by
  have h := absoluteTransitions F A ha
  exact ⟨h,h.realize,A.leibniz,A.frame_horizontal,A.covariant_change ha,h.parallelMaps⟩

theorem realizeRelative [FiniteDimensional ℂ F] (A : FrameCover Y)
    {p : Y → E} {B : Set E} (ha : A.relativeOn p B)
    (hp : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) p) (hc : ∀ y, p y ∈ B) :
    A.RelativeRealization F p := by
  have h := relativeTransitions F A ha hp hc
  exact ⟨h,h.realize,A.leibniz,A.frame_horizontal,A.vertical_change ha hp hc,h.parallelMaps⟩

theorem realizeLines [FiniteDimensional ℂ F] (A : FrameCover Y)
    {p : Y → E} {B : Set E} (hp : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) p) (hc : ∀ y, p y ∈ B) :
    (A.absolute → A.FlatRealization F) ∧ (A.relativeOn p B → A.RelativeRealization F p) :=
  ⟨A.realizeAbsolute F,fun h => A.realizeRelative F h hp hc⟩

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FrameCover
end

/-!
Relative horizontal lines on adapted chart domains. The total space Y
is only topological. Complex derivatives are taken on open test domains.
-/
noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FrameCover
set_option maxHeartbeats 2400000

variable {Y : Type*} [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def relativeTests (A : FrameCover Y) (p : Y → E) (B : Set E) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (V : TopologicalSpace.Opens F) (g : V → Y) (hg : Continuous g),
    MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) (p ∘ g) → (∀ z, p (g z) ∈ B) →
    (A.comap g hg).RelativeRealization F (p ∘ g)

theorem relativeOn.tests {A : FrameCover Y} {p : Y → E} {B : Set E}
    (ha : A.relativeOn p B) : A.relativeTests p B := by
  intro F _ _ _ V g hg hp hc
  exact (A.comap g hg).realizeRelative F (A.pullRelative g hg ha) hp hc

/-- On a common refinement the two inverse image atlases are equal.
In particular all the trivializations project to the same horizontal
frames, without identifying different coordinate spaces by fiat. -/
theorem overlapAtlas {U V W : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] (A : FrameCover Y)
    {g : U → Y} {g' : V → Y} {l : W → U} {r : W → V}
    (hg : Continuous g) (hg' : Continuous g') (hl : Continuous l) (hr : Continuous r)
    (e : ∀ w, g (l w) = g' (r w)) :
    (A.comap g hg).comap l hl = (A.comap g' hg').comap r hr := by
  change A.comap (g ∘ l) (hg.comp hl) = A.comap (g' ∘ r) (hg'.comp hr)
  have he : g ∘ l = g' ∘ r := funext e
  exact (show ∀ (a b : W → Y) (h : a = b) (ha : Continuous a) (hb : Continuous b),
    A.comap a ha = A.comap b hb from by rintro _ _ rfl _ _;rfl) _ _ he _ _

/-- Sections over common refinements can be compared using a horizontal
frame from either chart. Their comparison factor is a holomorphic unit
and the two vertical derivatives transform by its value. -/
theorem overlapComponents {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (W : TopologicalSpace.Opens F) {A : FrameCover Y} {p : Y → E} {B : Set E}
    (ha : A.relativeOn p B) {g : U → Y} {g' : V → Y} {l : W → U} {r : W → V}
    (hg : Continuous g) (hg' : Continuous g') (hl : Continuous l) (hr : Continuous r)
    (e : ∀ w, g (l w) = g' (r w))
    (hp : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) (p ∘ (g ∘ l)))
    (hc : ∀ w, p (g (l w)) ∈ B) (i j : W) :
    let D := (A.comap g hg).comap l hl
    let D' := (A.comap g' hg').comap r hr
    let t := fun w => value (D.weight i w - D'.weight j w)
    ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,ℂ) ∞ t (D.U i ∩ D'.U j) ∧
      (∀ w, t w ≠ 0) ∧
      (∀ w s, D'.coordinate j s w = t w * D.coordinate i s w) ∧
      ∀ w, w ∈ D.U i → w ∈ D'.U j → ∀ s,
        MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,ℂ) (D.coordinate i s) w →
        ∀ v, mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (p ∘ (g ∘ l)) w v = 0 →
          D'.covariant F j s w v = t w * D.covariant F i s w v := by
  rw [← A.overlapAtlas hg hg' hl hr e]
  let D := (A.comap g hg).comap l hl
  have h : D.RelativeRealization F (p ∘ (g ∘ l)) :=
    D.realizeRelative F (A.pullRelative (g ∘ l) (hg.comp hl) ha) hp hc
  exact ⟨h.1 i j,fun w => value_ne _,fun w s => D.change_coeff i j w (s w),
    h.2.2.2.2.1 i j⟩

theorem realizeTests {A : FrameCover Y} {p : Y → E} {B : Set E}
    (ha : A.relativeOn p B) : A.relativeTests p B ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (g : F → Y) (hg : Continuous g),
      MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) (p ∘ g) → (∀ z, p (g z) ∈ B) →
      (A.comap g hg).RelativeRealization F (p ∘ g) := by
  refine ⟨ha.tests,?_⟩
  intro F _ _ _ g hg hp hc
  exact (A.comap g hg).realizeRelative F (A.pullRelative g hg ha) hp hc

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FrameCover
end
