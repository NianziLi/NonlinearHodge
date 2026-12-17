import ComplexFiberBundle.Geometry.PeriodMaps.MarkedPeriodTwist
import ComplexFiberBundle.Geometry.FlatBundles.CompleteRiemannHilbert

/-! # The actual flat de Rham bundle of a marked rank-one family -/

noncomputable section
open Set Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [SecondCountableTopology E]
local notation "Z" => (Fin k → ℂ)
local notation "Torus" => (Fin k → ℂˣ) × (Fin k → ℂˣ)
local notation "IE" => 𝓘(ℂ,E)
local notation "IT" => 𝓘(ℂ,Z × Z)
local notation "IQ" => 𝓘(ℂ,E × (Z × Z))
local notation "IP" => ModelWithCorners.prod IE IT
variable (X : E → FamilyEnd k) (Y : E → (FamilyEnd k)ˣ)
variable (hX : Continuous X) (hY : Continuous Y)
local notation "Q" => Quotient (Setoid.ker (familyPeriodUnits X Y))

/-- The exponentiated periods with their standard complex structure. -/
def periodTorus (k : ℕ) : ComplexManifold.{0} where
  carrier := (Fin k → ℂˣ) × (Fin k → ℂˣ)
  model := (Fin k → ℂ) × (Fin k → ℂ)
  charted := torusChartedSpace (k := k)
  smoothAtlas := torusCoordinates_openEmbedding.isManifold_singleton
  hausdorff := inferInstance
  countableBasis := by
    letI : SecondCountableTopology ℂˣ := Units.isOpenEmbedding_val.isInducing.secondCountableTopology
    infer_instance

/-- The de Rham complex structure on the actual marked lattice quotient. -/
def deRhamPeriodManifold : ComplexManifold.{0} where
  carrier := Q
  model := E × (Z × Z)
  charted := (markedCoordinates_openEmbedding id IsOpenEmbedding.id X Y hX hY).singletonChartedSpace
  smoothAtlas := markedQuotient_manifold id IsOpenEmbedding.id X Y hX hY
  hausdorff := (familyQuotientHomeomorph X Y hX hY).symm.t2Space
  countableBasis := by
    letI : SecondCountableTopology ℂˣ := Units.isOpenEmbedding_val.isInducing.secondCountableTopology
    exact (familyQuotientHomeomorph X Y hX hY).isInducing.secondCountableTopology

theorem deRhamPeriodProduct_biholomorphic :
    letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
    letI := torusChartedSpace (k := k)
    ContMDiff IQ IP ⊤ (familyQuotientHomeomorph X Y hX hY) ∧
      ContMDiff IP IQ ⊤ (familyQuotientHomeomorph X Y hX hY).symm := by
  letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
  letI := torusChartedSpace (k := k)
  let F := familyQuotientHomeomorph X Y hX hY
  let c := markedCoordinates id X Y hX hY
  have hc : ContMDiff IQ IQ ⊤ c :=
    contMDiff_isOpenEmbedding (markedCoordinates_openEmbedding id IsOpenEmbedding.id X Y hX hY)
  have hp : ContMDiff IP IQ ⊤ (fun z : E × Torus => (z.1,torusCoordinates z.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hfst : ContMDiff IP IE ⊤ (Prod.fst : E × Torus → E) := contMDiff_fst
    have hsnd : ContMDiff IP IT ⊤ (Prod.snd : E × Torus → Torus) := contMDiff_snd
    have ht : ContMDiff IT IT ⊤ (torusCoordinates (k := k)) :=
      contMDiff_isOpenEmbedding torusCoordinates_openEmbedding
    exact hfst.prodMk (ht.comp hsnd)
  constructor
  · have fst : ContMDiff IQ IE ⊤ (fun z : Q => (F z).1) := by
      have f : ContMDiff IQ IE ⊤ (Prod.fst : E × (Z × Z) → E) :=
        (ContinuousLinearMap.fst ℂ E (Z × Z)).contDiff.contMDiff
      exact f.comp hc
    have snd : ContMDiff IQ IT ⊤ (fun z : Q => (F z).2) := by
      apply ContMDiff.of_comp_isOpenEmbedding (torusCoordinates_openEmbedding (k := k))
      have f : ContMDiff IQ IT ⊤ (Prod.snd : E × (Z × Z) → Z × Z) :=
        (ContinuousLinearMap.snd ℂ E (Z × Z)).contDiff.contMDiff
      exact f.comp hc
    exact fst.prodMk snd
  · apply ContMDiff.of_comp_isOpenEmbedding
      (markedCoordinates_openEmbedding id IsOpenEmbedding.id X Y hX hY)
    have eq : c ∘ F.symm = fun z => (z.1,torusCoordinates z.2) := by
      funext z
      change ((F (F.symm z)).1,torusCoordinates (F (F.symm z)).2) = _
      rw [Homeomorph.apply_symm_apply]
    rw [eq]
    exact hp

/-- The whole marked base is a single trivializing neighborhood. -/
def deRhamPeriodTrivialization : Bundle.Trivialization Torus (dolbeaultPeriodBase X Y) where
  toOpenPartialHomeomorph := (familyQuotientHomeomorph X Y hX hY).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun x _ := by
    induction x using Quotient.inductionOn with
    | _ z => rfl

/-- The horizontal splitting is the actual derivative of the section with
fixed exponentiated periods. -/
def deRhamPeriodLift (x : (deRhamPeriodManifold X Y hX hY).carrier) :
    letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
    TangentSequence.HorizontalLift (E := E × (Z × Z)) (B := E) (dolbeaultPeriodBase X Y) x := by
  letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
  letI := torusChartedSpace (k := k)
  let t := deRhamPeriodTrivialization X Y hX hY
  let q (b : E) := t.toOpenPartialHomeomorph.symm (b,(t x).2)
  have hx : x ∈ t.source := by change x ∈ (univ : Set Q); trivial
  let z : Q := x
  have hf : MDifferentiableAt IQ IE (dolbeaultPeriodBase X Y) z := by
    have h := ((deRhamPeriodProduct_biholomorphic X Y hX hY).1.mdifferentiable (by simp) z)
    have eq : Prod.fst ∘ (familyQuotientHomeomorph X Y hX hY) = dolbeaultPeriodBase X Y :=
      funext fun a => t.proj_toFun a (by change a ∈ (univ : Set Q); trivial)
    rw [← eq]
    exact mdifferentiableAt_fst.comp z h
  refine TangentSequence.splittingOfLocalSection ⟨q,t.symm_apply_mk_proj hx,?_,?_⟩ hf
  · let b : E := dolbeaultPeriodBase X Y z
    let y : Torus := (t z).2
    have h : MDifferentiableAt IP IQ t.toOpenPartialHomeomorph.symm (b,y) :=
      (deRhamPeriodProduct_biholomorphic X Y hX hY).2.mdifferentiable (by simp) (b,y)
    have k : MDifferentiableAt IE IP (fun s : E => (s,y)) b :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    exact h.comp b k
  · exact Filter.Eventually.of_forall (fun b => t.proj_symm_apply' (show b ∈ t.baseSet from mem_univ b))

/-- The marked de Rham model is a flat holomorphic bundle in the normal
flat-atlas interface, with the prescribed Gauss–Manin lift. -/
def deRhamPeriodHorizontalProducts :
    FlatCharts.HorizontalProducts (deRhamPeriodManifold X Y hX hY)
      (vectorComplexManifold E) (periodTorus k) (dolbeaultPeriodBase X Y)
      (deRhamPeriodLift X Y hX hY) PUnit where
  chart _ := deRhamPeriodTrivialization X Y hX hY
  indexAt _ := PUnit.unit
  covers _ := mem_univ _
  forward _ z _ := by
    letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
    letI := torusChartedSpace (k := k)
    exact (deRhamPeriodProduct_biholomorphic X Y hX hY).1.mdifferentiable (by simp) (show Q from z)
  inverse _ z _ := by
    letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
    letI := torusChartedSpace (k := k)
    exact (deRhamPeriodProduct_biholomorphic X Y hX hY).2.mdifferentiable (by simp) (show E × Torus from z)
  horizontal _ b hb y v := by
    letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
    letI := torusChartedSpace (k := k)
    let t := deRhamPeriodTrivialization X Y hX hY
    have h := t.apply_symm_apply' hb (x := y)
    have p := t.proj_symm_apply' (x := y) hb
    change mfderiv IE IQ (fun a => t.toOpenPartialHomeomorph.symm (a,y)) b v =
      mfderiv IE IQ (fun a => t.toOpenPartialHomeomorph.symm (a,(t (t.toOpenPartialHomeomorph.symm (b,y))).2))
        (dolbeaultPeriodBase X Y (t.toOpenPartialHomeomorph.symm (b,y))) v
    rw [h,p]


/-- In the marked complex chart on the de Rham quotient the actual
Gauss–Manin splitting is the derivative of a constant-period section. -/
theorem deRhamPeriodLift_coordinates (x : (deRhamPeriodManifold X Y hX hY).carrier) (u : E) :
    ((deRhamPeriodLift X Y hX hY x).val u : E × (Z × Z)) = (u,0) := by
  letI : ChartedSpace (E × (Z × Z)) Q := (deRhamPeriodManifold X Y hX hY).charted
  letI := torusChartedSpace (k := k)
  let t := deRhamPeriodTrivialization X Y hX hY
  let b := dolbeaultPeriodBase X Y x
  let q (r : E) := t.toOpenPartialHomeomorph.symm (r,(t x).2)
  have diff : MDifferentiableAt IE IQ q b :=
    (((deRhamPeriodProduct_biholomorphic X Y hX hY).2.mdifferentiable (by simp))
      (b,(t x).2)).comp b (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  let c := markedCoordinates id X Y hX hY
  let e := markedCoordinates_openEmbedding id IsOpenEmbedding.id X Y hX hY
  have chart : (chartAt (E × (Z × Z)) (q b) : Q → E × (Z × Z)) = c :=
    e.singletonChartedSpace_chartAt_eq
  have eq : c ∘ q = fun r => (r,torusCoordinates (t x).2) := by
    funext r
    change (Prod.map id torusCoordinates)
      (familyQuotientHomeomorph X Y hX hY ((familyQuotientHomeomorph X Y hX hY).symm (r,(t x).2))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  have der := diff.hasMFDerivAt.2
  change HasFDerivWithinAt _ _ (Set.range IE) _ at der
  let D : E →L[ℂ] E × (Z × Z) := mfderiv IE IQ q b
  have h : HasFDerivAt (c ∘ q) D b := by
    simpa [writtenInExtChartAt, mfld_simps, chart,hasFDerivWithinAt_univ] using! der
  have hc : HasFDerivAt (c ∘ q)
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] Z × Z)) b := by
    rw [eq]
    exact (hasFDerivAt_id b).prodMk (hasFDerivAt_const (torusCoordinates (t x).2) b)
  change D u = (u,0)
  rw [← h.fderiv,hc.fderiv]
  rfl

variable [NormedSpace ℝ E]
local notation "C" => Coordinates (Fin k → ℝ)

/-- The derivative of the real logarithmic-period representative is the
Gauss–Manin lift of the holomorphic de Rham bundle, in the common chart. -/
theorem deRhamPeriodLift_of_logPeriods (b u : E) (z : C)
    (hX' : ContDiffAt ℝ ∞ X b) (hY' : ContDiffAt ℝ ∞ (fun r => (Y r).val) b) :
    let a := fun r : E => familyOfPeriod X Y (r,z)
    let x : (deRhamPeriodManifold X Y hX hY).carrier := Quotient.mk _ (a b)
    fderiv ℝ (markedQuotientProjection X Y) (a b)
      (u,fderiv ℝ (fun r => (a r).2) b u) =
        ((deRhamPeriodLift X Y hX hY x).val u : E × (Z × Z)) := by
  intro a x
  rw [deRhamPeriodLift_coordinates]
  exact markedQuotient_GaussManin X Y b u z hX' hY'

end NonlinearHodge.PaperGeometry.PeriodCoordinates
