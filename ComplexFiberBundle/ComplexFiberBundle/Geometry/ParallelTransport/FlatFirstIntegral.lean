import ComplexFiberBundle.Geometry.ParallelTransport.ComplexFrobeniusChart
import ComplexFiberBundle.Geometry.ParallelTransport.FirstIntegralPlaques
import ComplexFiberBundle.Geometry.WeilCriterion.WeilSlopeAtlas
import ComplexFiberBundle.Geometry.PeriodMaps.RankOneHiggsQuotient

/-! # Holomorphic Frobenius in the original adapted bundle charts -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology Metric
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

section

variable {X B : ComplexManifold} {V ι : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SecondCountableTopology V]
  {f : X.carrier → B.carrier} {U : CoverDolbeault.OpenCover X.carrier ι}
  (k : AdaptedFrames.Atlas (E := X.model) (B := B.model) f U V)
  (σ : k.HolomorphicLift)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IV" => 𝓘(ℂ,V)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IP" => (𝓘(ℂ,B.model).prod 𝓘(ℂ,V))

/-- The horizontal graph coefficient of the actual lift in an adapted
chart. Only its restriction to the chart target is used. -/
def coordinateSlope (i : ι) (q : B.model × V) : B.model →L[ℂ] V := by
  classical
  exact if h : (k.chart i).symm q ∈ U.U i
    then (k.slopesFromLift σ).slope i ⟨(k.chart i).symm q,h⟩ else 0

/-- The coordinate vector field obtained by lifting a constant base vector. -/
def coordinateHorizontal (i : ι) (v : B.model) (q : B.model × V) : B.model × V :=
  (v, coordinateSlope k σ i q v)

/-- Vanishing of the curvature bracket of horizontal lifts of constant
base directions, in the actual adapted coordinates of the splitting. -/
def FlatInAdaptedCharts : Prop :=
  ∀ i q, q ∈ (k.chart i).target → ∀ u v : B.model,
    fderiv ℂ (coordinateHorizontal k σ i v) q (coordinateHorizontal k σ i u q) =
    fderiv ℂ (coordinateHorizontal k σ i u) q (coordinateHorizontal k σ i v q)

omit [FiniteDimensional ℂ V] [SecondCountableTopology V] in
theorem flatInAdaptedCharts_iff_lieBracket_zero :
    FlatInAdaptedCharts k σ ↔ ∀ i q, q ∈ (k.chart i).target → ∀ u v : B.model,
      VectorField.lieBracket ℂ (coordinateHorizontal k σ i u)
        (coordinateHorizontal k σ i v) q = 0 := by
  constructor
  · intro h i q hq u v
    exact sub_eq_zero.mpr (h i q hq u v)
  · intro h i q hq u v
    exact sub_eq_zero.mp (h i q hq u v)

omit [FiniteDimensional ℂ V] [SecondCountableTopology V] in
/-- The coordinate slope of a holomorphic splitting is holomorphic on
the target of each adapted chart. -/
theorem coordinateSlope_holomorphic
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt IP IX (k.chart i).symm (k.chart i x.val))
    (i : ι) : DifferentiableOn ℂ (coordinateSlope k σ i) (k.chart i).target := by
  let e := k.chart i
  intro q hq
  have coverMem (w : B.model × V) (hw : w ∈ e.target) : e.symm w ∈ U.U i := by
    change e.symm w ∈ (U.U i : Set X.carrier)
    rw [← k.source i]
    exact e.map_target hw
  let z : U.U i := ⟨e.symm q,coverMem q hq⟩
  obtain ⟨g, hg, O, hO, sub, eq⟩ := (k.slopesFromLift σ).hol i z
  have inv : MDifferentiableAt IP IX e.symm q := by
    have eEq : (k.chart i) z.val = q := e.right_inv hq
    exact eEq ▸ inverseHol i z
  have dg := hg.comp q inv
  have near : coordinateSlope k σ i =ᶠ[𝓝 q] fun w => g (e.symm w) := by
    filter_upwards [(e.continuousAt_symm hq) (O.isOpen.mem_nhds hO)] with w hw
    unfold coordinateSlope
    have hm : (k.chart i).symm w ∈ U.U i := sub hw
    rw [dif_pos hm]
    exact (eq ⟨e.symm w,hw⟩).symm
  have dg' : MDifferentiableAt 𝓘(ℂ, B.model × V) 𝓘(ℂ, B.model →L[ℂ] V)
      (fun w => g (e.symm w)) q := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact dg
  exact (dg'.differentiableAt.congr_of_eventuallyEq near).differentiableWithinAt

/-- Holomorphic Frobenius for the original horizontal splitting in any
finite base dimension. The common first integrals are obtained by composing
the flows of lifted constant coordinate fields and applying the inverse
function theorem in the actual adapted charts. -/
theorem flat_firstIntegral
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt IP IX (k.chart i).symm (k.chart i x.val))
    (flat : FlatInAdaptedCharts k σ) (x : X.carrier) :
    Nonempty (FirstIntegral (X := X) (B := B) (f := f)
      σ.val (PeriodCoordinates.vectorComplexManifold V) x) := by
  classical
  obtain ⟨i, hi⟩ := U.covers x
  let e := k.chart i
  have hx : x ∈ e.source := (k.source i).symm ▸ hi
  have coverMem (y : X.carrier) (hy : y ∈ e.source) : y ∈ U.U i := by
    change y ∈ (U.U i : Set X.carrier)
    rw [← k.source i]
    exact hy
  let slope := (k.slopesFromLift σ).slope i
  let F := coordinateSlope k σ i
  have rhs (q : B.model × V) (hq : q ∈ e.target) :
      F q = slope ⟨e.symm q, coverMem _ (e.map_target hq)⟩ := dif_pos _
  have eD : e.MDifferentiable IX IP :=
    ⟨fun y hy => (k.total_derivative i ⟨y,coverMem y hy⟩).mdifferentiableAt.mdifferentiableWithinAt,
      fun q hq => by
        have H := inverseHol i ⟨e.symm q, coverMem _ (e.map_target hq)⟩
        rw [show (k.chart i) (e.symm q) = q from e.right_inv hq] at H
        exact H.mdifferentiableWithinAt⟩
  have hol : DifferentiableOn ℂ F e.target := coordinateSlope_holomorphic k σ inverseHol i
  let p := e x
  let coords := (Module.finBasis ℂ B.model).equivFunL
  have fieldHol (j : Fin (Module.finrank ℂ B.model)) :
      DifferentiableOn ℂ (ComplexODE.horizontalField coords F j) e.target :=
    (differentiableOn_const _).prodMk (hol.clm_apply (differentiableOn_const _))
  have commute (j l : Fin (Module.finrank ℂ B.model)) (q : B.model × V) (hq : q ∈ e.target) :
      fderiv ℂ (ComplexODE.horizontalField coords F l) q
          (ComplexODE.horizontalField coords F j q) =
        fderiv ℂ (ComplexODE.horizontalField coords F j) q (ComplexODE.horizontalField coords F l q) :=
    flat i q hq _ _
  obtain ⟨H⟩ := ComplexODE.exists_horizontalGraphChart coords F e.open_target (e.map_source hx)
    fieldHol commute
  have Hdiff (g : (B.model × V) → B.model × V) {q : B.model × V} (hg : DifferentiableAt ℂ g q) :
      MDifferentiableAt IP IP g q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.mdifferentiableAt
  have HD : H.chart.MDifferentiable IP IP :=
    ⟨fun q hq => (Hdiff H.chart (H.forward q hq)).mdifferentiableWithinAt,
      fun q hq => (Hdiff H.chart.symm (H.backward q hq)).mdifferentiableWithinAt⟩
  let c := e.trans H.chart.symm
  have hc : x ∈ c.source := by
    refine ⟨hx, ?_⟩
    change p ∈ H.chart.target
    have fixed : H.chart (0, p.2) = p := H.fixes_center
    have mapped : H.chart (0, p.2) ∈ H.chart.target := H.chart.map_source H.center
    exact Eq.mp (congrArg (fun q : B.model × V => q ∈ H.chart.target) fixed) mapped
  have cD : c.MDifferentiable IX IP := eD.trans HD.symm
  let label : X.carrier → V := fun y => (c y).2
  have reg (y : X.carrier) (hy : y ∈ c.source) : MDifferentiableAt IX IV label y :=
    mdifferentiableAt_snd.comp y (cD.mdifferentiableAt hy)
  have snd_eq (y : X.carrier) (hy : y ∈ c.source) (w : X.model) :
      ((cD.mfderiv hy) w).2 = mfderiv IX IV label y w := by
    change _ = mfderiv IX IV (Prod.snd ∘ c) y w
    rw [mfderiv_comp y mdifferentiableAt_snd (cD.mdifferentiableAt hy), mfderiv_snd]
    rfl
  have vertical (y : X.carrier) (hy : y ∈ c.source) (v : B.model) :
      cD.mfderiv hy ((σ.val y).val v) = (k.baseD i ⟨y,coverMem y hy.1⟩ v, 0) := by
    let z : U.U i := ⟨y,coverMem y hy.1⟩
    let u := k.baseD i z v
    have old := k.slopesFromLift_coordinates σ i z u
    change k.totalD i z ((σ.val y).val ((k.baseD i z).symm (k.baseD i z v))) = _ at old
    rw [ContinuousLinearEquiv.symm_apply_apply] at old
    have rhsVal : F (e y) = slope z := by
      rw [rhs _ (e.map_source hy.1)]
      simp only [e.left_inv hy.1]
      rfl
    have cf : (mfderiv IP IP H.chart.symm (e y) :
        (B.model × V) →L[ℂ] (B.model × V)) = fderiv ℂ H.chart.symm (e y) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      rfl
    change mfderiv IX IP (H.chart.symm ∘ e) y ((σ.val y).val v) = (u, 0)
    have d₁ : MDifferentiableAt IX IP e y := eD.mdifferentiableAt hy.1
    have d₂ : MDifferentiableAt IP IP H.chart.symm (e y) := HD.mdifferentiableAt_symm hy.2
    have de : mfderiv IX IP e y = (k.totalD i z).toContinuousLinearMap :=
      (k.total_derivative i z).mfderiv
    rw [mfderiv_comp y d₂ d₁, de, cf]
    change fderiv ℂ H.chart.symm (e y) (k.totalD i z ((σ.val y).val v)) = (u, 0)
    rw [old]
    change fderiv ℂ H.chart.symm (e y) (u, slope z u) = (u, 0)
    rw [← rhsVal]
    exact H.inverse_fderiv_horizontal hy.2 u
  refine ⟨⟨c.source, c.open_source, hc, label, reg, ?_, ?_⟩⟩
  · intro y hy
    ext w
    constructor
    · intro hw
      let z : U.U i := ⟨y,coverMem y hy.1⟩
      let v := (k.baseD i z).symm ((cD.mfderiv hy w).1)
      refine LinearMap.mem_range.mpr ⟨v, ?_⟩
      apply (cD.mfderiv hy).injective
      refine (vertical y hy v).trans ?_
      apply Prod.ext
      · exact (k.baseD i z).apply_symm_apply _
      · change mfderiv IX IV label y w = 0 at hw
        exact ((snd_eq y hy w).trans hw).symm
    · rintro ⟨v,rfl⟩
      change mfderiv IX IV label y ((σ.val y).val v) = 0
      exact (snd_eq y hy ((σ.val y).val v)).symm.trans
        (congrArg Prod.snd (vertical y hy v))
  · intro w
    refine ⟨(cD.mfderiv hc).symm (0,w), ?_⟩
    exact (snd_eq x hc _).symm.trans (congrArg Prod.snd ((cD.mfderiv hc).apply_symm_apply (0,w)))

end

end NonlinearHodge.PaperGeometry.FlatCharts
