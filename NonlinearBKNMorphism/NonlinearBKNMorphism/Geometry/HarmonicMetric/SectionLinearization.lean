import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionAtlas
import NonlinearBKNMorphism.Geometry.Linearization.FlatSection
import NonlinearBKNMorphism.Geometry.Sections.TotalConnection

/-!
# The flat and Higgs linearizations on the vertical tangent

We compare the connection of Theorem 1.5 with the sign of the Higgs
matrix of Theorem 4.28. In particular the nonlinear flatness test can
be made using the given real connection in ordinary product coordinates.
-/


noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local instance linearizationRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
namespace Centered

variable (C : Centered P u) (O : Operators P) {s : S}
    (hs : s ∈ C.base.source) {y : B × E}

/-- Ordinary local coefficient of the given real horizontal lift. -/
def realCoefficient (K : RealConnection B E P.f) (y : B × E) : B →L[ℝ] E :=
  letI : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let x := C.total.symm y
  LinearMap.toContinuousLinearMap
    ((fiberComponentD B E C.product.g x).comp
      ((K.lift x).comp (Linearization.baseD C.base.symm y.1).toLinearMap))

variable {K : RealConnection B E P.f} (hK : IsTotalConnection P O.A O.D O.θ O.θbar K)

include hK in
/-- Both quotient lifts together are exactly the original real lift. -/
theorem flatLift_eq (hy : y ∈ C.total.target) (v : B) :
    (C.data O).flatLift v y = C.realCoefficient K y v := by
  let x := C.total.symm y
  let b := Linearization.baseD C.base.symm y.1 v
  let L := fiberComponentD B E C.product.g x
  let R := reader L
  have e (a : B) : R (cMap (K.lift x) (incl10 a)) + R (cMap (K.lift x) (incl01 a)) =
      L (K.lift x a) := by
    change (2 : ℂ)⁻¹ • (L (K.lift x a) + Complex.I • L (K.lift x (-(Complex.I • a)))) +
      (2 : ℂ)⁻¹ • (L (K.lift x a) + Complex.I • L (K.lift x (Complex.I • a))) = _
    rw [map_neg, map_neg, smul_neg, ← sub_eq_add_neg, ← smul_add,sub_add_add_cancel]
    exact half_complex _
  have h (Z W : ComplexTangent B E x) (he : (P.T01 x).mkQ Z = (P.T01 x).mkQ W) :
      R Z = R W :=
    read_same _ (P.J x) (P.square x) _ (C.product.cr _ (C.total.map_target hy)) Z W
      ((quotient_eq_iff _ _ _).mp he)
  have ht : R (cMap (K.lift x) (incl10 b)) =
      R (representative P O.A O.D true x b) + R (O.θ.field x b).val := by
    rw [← map_add]
    apply h
    rw [map_add,class_eq]
    exact hK.1 x b
  have hu : R (cMap (K.lift x) (incl01 b)) =
      R (representative P O.A O.D false x b) + R (O.θbar x (baseBar b)).val := by
    rw [← map_add]
    apply h
    rw [map_add,class_eq]
    exact hK.2 x (baseBar b)
  have hH : (C.data O).H v y = C.horizontal O true v y + C.horizontal O false v y :=
    C.realLift_eq O hy v
  change (C.data O).H v y + (C.data O).T v y + (C.data O).U v y = _
  rw [hH,C.theta_eq O hy,C.thetaBar_eq O hy,C.direction_eq hy]
  change R (representative P O.A O.D true x b) + R (representative P O.A O.D false x b) +
    R (O.θ.field x b).val + R (O.θbar x (baseBar b)).val = L (K.lift x b)
  rw [← e,ht,hu]
  abel

include hK in
theorem flatLift_germ (hy : y ∈ C.total.target) (v : B) :
    (C.data O).flatLift v =ᶠ[𝓝 y] RealChart.lift (C.realCoefficient K) (fun _ => v) :=
  (C.total.open_target.eventually_mem hy).mono fun _ ht => C.flatLift_eq O hK ht v

include hK in
theorem curvature_eq (hy : y ∈ C.total.target) (v w : B) :
    curvature (C.data O).flatLift v w y =
      RealChart.curvature (C.realCoefficient K) (fun _ => v) (fun _ => w) y := by
  have ev := C.flatLift_germ O hK hy v
  have ew := C.flatLift_germ O hK hy w
  have e (v : B) (a : E) (f : B × E → E) :
      fderiv ℝ f y (v,a) = fderiv ℝ f y (v,0) + fderiv ℝ f y (0,a) := by
    rw [← map_add]
    simp
  have hb : VectorField.lieBracket ℝ (fun _ : B => v) (fun _ => w) = 0 := by
    funext t
    simp [VectorField.lieBracket]
  unfold RealChart.curvature
  rw [hb,← ev.fderiv_eq,← ew.fderiv_eq,← ev.eq_of_nhds,← ew.eq_of_nhds,
    e v ((C.data O).flatLift v y),e w ((C.data O).flatLift w y)]
  simp only [curvature,base,vbracket,act,Pi.add_apply,Pi.sub_apply,RealChart.lift,
    Pi.zero_apply,map_zero]
  abel

variable (hf : IsFlat u K)

include hs hf in
theorem flat_graph : fderiv ℝ (C.product.localGraph u) (C.base s) =
    C.realCoefficient K (C.base s,C.product.localGraph u (C.base s)) := by
  ext v
  have e := graph_fderiv P u (C.product.adapted (s := s) (u := u) (C.source _ hs)) v
  change fderiv ℝ (C.product.localGraph u) (C.base s) v =
    baseComponentD P u C.product.g (C.base.symm (C.base s))
      (Linearization.baseD C.base.symm (C.base s) v) at e
  have d := (C.product.fiberAt (x := u.map s) (C.source s hs)).mdifferentiableAt (by simp)
  rw [C.base.left_inv hs,fiberCoordinate_chain P u _ _ d,LinearMap.comp_apply,
    (isFlat_iff u K).mp hf] at e
  change _ = fiberComponentD B E C.product.g
    (C.total.symm (C.base s,C.product.localGraph u (C.base s)))
    (K.lift _ (Linearization.baseD C.base.symm (C.base s) v))
  have hz : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
  rw [hz,C.inverse hs]
  exact e

include hs hf hK in
theorem flat_zero (v : B) : (C.data O).flatLift v (C.base s,0) = 0 := by
  have d := C.flat_graph hs hf
  have hz : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
  rw [hz,(C.graph_zero hs).fderiv_eq,fderiv_const_apply] at d
  rw [C.flatLift_eq O hK (C.target hs), ← d]
  rfl

include hs hf hK in
/-- The flat pullback of Section 2 has matrix minus the first jet.
The calculation assumes only flatness of the section. -/
theorem flat_pullback (v : B) (W : B → E) (A : B × E → E →L[ℝ] E →L[ℝ] E)
    (hr : Regular ((C.data O).flatLift v) (C.base s)) :
    RealChart.pullback (C.realCoefficient K) (C.product.localGraph u) A
      (fun _ => v) W (C.base s) =
        fderiv ℝ W (C.base s) v + (-lin (C.data O).flatLift) v (C.base s) (W (C.base s)) := by
  have hz : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
  rw [RealChart.pullback_eq_horizontal (C.flat_graph hs hf),RealChart.horizontal,hz,
    ← (C.flatLift_germ O hK (C.target hs) v).fderiv_eq, ← jet_eq hr]
  simp only [lin,Pi.neg_apply,neg_apply,sub_eq_add_neg]

include hs hK in
theorem flat_curvature
    (h : ∀ v w, ∀ᶠ z in 𝓝 (0:E), RealChart.curvature (C.realCoefficient K)
      (fun _ => v) (fun _ => w) (C.base s,z) = 0) (v w : B) :
    ∀ᶠ z in 𝓝 (0:E), curvature (C.data O).flatLift v w (C.base s,z) = 0 := by
  have k : ContinuousAt (fun z : E => (C.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [k.eventually (C.total.open_target.mem_nhds (C.target hs)),h v w] with z hz h'
  exact (C.curvature_eq O hK hz v w).trans h'

include hs hK hf in
theorem flat_matrix (hr : ∀ v, Regular ((C.data O).flatLift v) (C.base s))
    (h : ∀ v w, ∀ᶠ z in 𝓝 (0:E), RealChart.curvature (C.realCoefficient K)
      (fun _ => v) (fun _ => w) (C.base s,z) = 0) (v w : B) (a : E) :
    matrixCurvature (-lin (C.data O).flatLift) v w (C.base s) a = 0 :=
  flat_linearization hr (C.flat_zero O hs hK hf) (C.flat_curvature O hs hK h) v w a

local instance finiteLinearized : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E

include hs in
/-- A vertical field vanishing at the section has covariant derivative
equal to its first fiber jet, for the intrinsic connection of Section 2. -/
theorem vertical_jet (N : FiberConnection P) (U : (x : X) → P.T10 x)
    (hU : SmoothComplexAt B E (fun y => (U y).val) (u.map s))
    (g : FieldCoeff B E) (hg : Regular g (C.base s))
    (he : C.product.components U =ᶠ[𝓝 (C.base s,0)] g)
    (hz : g (C.base s,0) = 0) (a : E) :
    C.product.frame (C.source s hs)
      (N.cov (u.map s) U (C.product.constant a (u.map s))) =
      jet g (C.base s) a := by
  have h : C.product.c (u.map s) = (C.base s,0) := C.section_coord hs
  have z : C.product.frame (C.source s hs) (U (u.map s)) = 0 := by
    rw [← C.product.components_frame _ (C.source s hs), h, he.eq_of_nhds, hz]
  rw [N.cov_formula C.product U (C.source s hs) hU, z, map_zero,add_zero,
    ProductChart.partialComponent,h,he.fderiv_eq,← jet_eq hg,← jet_eq hg,map_smul]
  exact NzLean.ComplexGeometry.AssociatedBundle.coeff10_base _

include hs in
theorem higgs_jet (N : FiberConnection P) (v : B)
    (hr : Regular ((C.data O).T v) (C.base s))
    (hu : IsHiggsSection P u O.D O.θ) (a : E) :
    C.product.frame (C.source s hs)
      (N.cov (u.map s) (fun x => O.θ.field x (C.argument v x)) (C.product.constant a (u.map s))) =
      (C.data O).higgs v (C.base s) a := by
  have h : SmoothBaseAt B E P.f (fun y => incl10 (C.argument v y)) (u.map s) := by
    obtain ⟨t,ht,hr,hi⟩ := C.argument_smooth hs v
    refine ⟨t,ht,hr,?_⟩
    change ContMDiffAt _ _ _ (fun y => inChartD ℂ (chartAt B t) (P.f y)
      (-(Complex.I • C.argument v y))) _
    simp only [map_neg]
    exact hi.neg
  refine C.vertical_jet hs N (fun x => O.θ.field x (C.argument v x))
    (O.θ.smooth _ _ h) _ hr ?_ ?_ a
  · filter_upwards [C.total.open_target.mem_nhds (C.target hs)] with y hy
    rw [C.theta_eq O hy, C.argument_eq v hy]
    rfl
  · have hz : O.θ.field (u.map s) = 0 := ((isHiggsSection_iff P u O.D O.θ).mp hu).2 s
    rw [C.theta_eq O (C.target hs),C.inverse hs,hz]
    simp [readCoord]

include hs hK hf in
theorem conjugate_jet (N : FiberConnection P) (v : B)
    (hr : Regular ((C.data O).U v) (C.base s)) (hb : SmoothConjugateField P O.θbar)
    (hu : IsHiggsSection P u O.D O.θ) (a : E) :
    C.product.frame (C.source s hs)
      (N.cov (u.map s) (fun x => O.θbar x (baseBar (C.argument v x)))
        (C.product.constant a (u.map s))) = lin (C.data O).U v (C.base s) a := by
  refine C.vertical_jet hs N (fun x => O.θbar x (baseBar (C.argument v x)))
    (hb _ _ (C.argument_smooth hs v)) _ hr ?_ ((C.zeros O hs hK hu hf).2.2 v) a
  filter_upwards [C.total.open_target.mem_nhds (C.target hs)] with y hy
  rw [C.thetaBar_eq O hy,C.argument_eq v hy]
  rfl

theorem part01_eq (hy : y ∈ C.total.target) (v : B) :
    part01 (C.data O).H v y = C.horizontal O false v y := by
  change (2 : ℂ)⁻¹ • (C.realLift O v y + Complex.I • C.realLift O (Complex.I • v) y) = _
  rw [C.realLift_eq O hy, C.realLift_eq O hy,
    (C.horizontal_linear O hy true v v Complex.I).2,
    (C.horizontal_linear O hy false v v Complex.I).2]
  have ht : twist true Complex.I = Complex.I := rfl
  have hu : twist false Complex.I = -Complex.I := Complex.conj_I
  rw [ht,hu,neg_smul, smul_add Complex.I, smul_neg, smul_smul Complex.I Complex.I,
    smul_smul Complex.I Complex.I,Complex.I_mul_I, neg_one_smul,neg_one_smul,neg_neg]
  rw [show ∀ a b : E, a + b + (-a + b) = b + b from fun _ _ => by abel]
  exact half_complex _

include hs in
/-- The (0,1) matrix is the negative vertical derivative of the *given*
Dolbeault lift. This computation is independent of any choice of Higgs field. -/
theorem dbar_jet (hr : ∀ v, Regular ((C.data O).H v) (C.base s)) (v : B) :
    matrix01 (C.data O).chern v (C.base s) =
      -verticalD (C.horizontal O false v) (C.base s,0) := by
  have k : ContinuousAt (fun z : E => (C.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  have d : fiber (part01 (C.data O).H v) (C.base s) =ᶠ[𝓝 (0:E)]
      fiber (C.horizontal O false v) (C.base s) :=
    (k.eventually (C.total.open_target.mem_nhds (C.target hs))).mono fun _ h => C.part01_eq O h v
  rw [Chart.chern,induced_dbar hr]
  exact congrArg Neg.neg (d.fderiv_eq (𝕜 := ℂ))

include hs in
theorem pseudo_curvature (h : HiggsAt (C.horizontal O false) (C.data O).T (C.base s)) :
    HiggsAt (part01 (C.data O).H) (C.data O).T (C.base s) := by
  have k : ContinuousAt (fun z : E => (C.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  have e (v : B) {z : E} (hz : (C.base s,z) ∈ C.total.target) :
      part01 (C.data O).H v =ᶠ[𝓝 (C.base s,z)] C.horizontal O false v :=
    (C.total.open_target.eventually_mem hz).mono fun _ h' => C.part01_eq O h' v
  refine ⟨?_,?_,h.commute⟩
  · intro v w
    filter_upwards [k.eventually (C.total.open_target.mem_nhds (C.target hs)),h.integrable v w]
      with z hz h'
    simpa only [dbar,base,vbracket,act,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      (e v hz).eq_of_nhds,(e w hz).eq_of_nhds,(e v hz).fderiv_eq,(e w hz).fderiv_eq] using h'
  · intro v w
    filter_upwards [k.eventually (C.total.open_target.mem_nhds (C.target hs)),h.holomorphic v w]
      with z hz h'
    simpa only [vbracket,act,Pi.sub_apply,Pi.add_apply,
      (e v hz).eq_of_nhds,(e v hz).fderiv_eq] using h'

include hs in
/-- The Higgs half of Theorem 1.5 needs only the Higgs section equation.
There is no flatness assumption on this section. -/
theorem linear_higgs (hu : IsHiggsSection P u O.D O.θ)
    (hr : ∀ v, Regular (C.horizontal O false v) (C.base s))
    (ht : ∀ v, Regular ((C.data O).T v) (C.base s))
    (hg : HiggsAt (C.horizontal O false) (C.data O).T (C.base s)) :
    LinearHiggsAt (-lin (C.horizontal O false)) (C.data O).higgs (C.base s) := by
  obtain ⟨hd,hθ⟩ := (isHiggsSection_iff P u O.D O.θ).mp hu
  refine higgs_linearization hr ht ?_ ?_ hg
  · intro v
    have h := intrinsic_eq_defect P u O.A O.D
      (C.product.adapted (u := u) (s := s) (C.source s hs)) false v
    have e : intrinsic P u O.A O.D false C.base.symm C.product.g v (C.base s) = 0 := by
      unfold intrinsic
      rw [C.base.left_inv hs]
      simp [hd,readCoord]
    change intrinsic P u O.A O.D false C.base.symm C.product.g v (C.base s) =
      defect false (C.horizontal O false v) (C.product.localGraph u) v (C.base s) at h
    have hz : C.product.localGraph u (C.base s) = 0 := (C.graph_zero hs).eq_of_nhds
    rw [e,defect,hz,delta_congr (C.graph_zero hs)] at h
    simpa [delta,splitC,NzLean.ComplexGeometry.AssociatedBundle.coeff01] using h.symm
  · intro v
    have hz : O.θ.field (u.map s) = 0 := hθ s
    rw [C.theta_eq O (C.target hs),C.inverse hs,hz]
    simp [readCoord]

local instance completeModel : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

include hs hK hf in
/-- The flat pullback of the real connection corresponds to the negative
Higgs field, as in Theorem 1.5. The matrix in Theorem 4.28 uses the
positive Higgs field and is related to this one by metric duality. -/
theorem signed_pullback (hu : IsHiggsSection P u O.D O.θ)
    (ha : (C.data O).AdaptedAt (C.base s)) (v : B) (W : B → E)
    (A : B × E → E →L[ℝ] E →L[ℝ] E) :
    RealChart.pullback (C.realCoefficient K) (C.product.localGraph u) A
      (fun _ => v) W (C.base s) =
      fderiv ℝ W (C.base s) v +
        ((C.data O).chern v (C.base s) - (C.data O).higgs v (C.base s) -
          ContinuousLinearMap.adjoint ((C.data O).higgs v (C.base s))) (W (C.base s)) := by
  have h := Chart.linearized_adjoint ha (C.higgsFlat O hs hK hu hf) v
  have e : (-lin (C.data O).flatLift) v (C.base s) =
      (C.data O).chern v (C.base s) - (C.data O).higgs v (C.base s) -
      ContinuousLinearMap.adjoint ((C.data O).higgs v (C.base s)) := by
    rw [← h]
    change -jet ((C.data O).H v + (C.data O).T v + (C.data O).U v) (C.base s) =
      -jet ((C.data O).H v) (C.base s) - jet ((C.data O).T v) (C.base s) -
        jet ((C.data O).U v) (C.base s)
    rw [((ha.hreg v).add (ha.treg v)).jet_add (ha.ureg v), (ha.hreg v).jet_add (ha.treg v)]
    abel
  rw [C.flat_pullback O hs hK hf v W A (ha.flatLift_regular v), e]

end Centered

namespace CenteredCover

variable (F : CenteredCover P u ι) {O : Centered.Operators P}
    (h : F.Conditions O) (hA : RelativeLift O.A) (hD : Lifting O.D)

local instance completeFiber : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- No equation on the linear data is assumed. The curvature input uses
the real lift of K, and the pseudocurvature uses the Dolbeault splitting
and the original Higgs field. -/
theorem harmonic_of_flat {K : RealConnection B E P.f}
    (hK : IsTotalConnection P O.A O.D O.θ O.θbar K)
    (hu : IsHiggsSection P u O.D O.θ) (hf : IsFlat u K)
    (hF : ∀ i s, s ∈ (F.chart i).base.source → ∀ v w,
      ∀ᶠ z in 𝓝 (0:E), RealChart.curvature ((F.chart i).realCoefficient K)
        (fun _ => v) (fun _ => w) ((F.chart i).base s,z) = 0)
    (hG : ∀ i s, s ∈ (F.chart i).base.source →
      HiggsAt ((F.chart i).horizontal O false) ((F.chart i).data O).T ((F.chart i).base s)) :
    let A := F.atlas h hA hD
    ContMDiffVectorBundle ∞ E A.realBundle.Fiber IB ∧ A.LinearHarmonic := by
  apply F.harmonic h hA hD hK hu hf
  · intro i t ht
    have hs := (F.chart i).base.map_target ht
    have d := (F.chart i).flat_curvature O hs hK (hF i _ hs)
    rwa [(F.chart i).base.right_inv ht] at d
  · intro i t ht
    have hs := (F.chart i).base.map_target ht
    have d := (F.chart i).pseudo_curvature O hs (hG i _ hs)
    rwa [(F.chart i).base.right_inv ht] at d

end CenteredCover
end NonlinearBKNMorphism.HarmonicMetric
