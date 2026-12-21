import NonlinearBKNMorphism.Geometry.Linearization.FanoSectionBundles

/-!
# The gauge between a centered chart and a holomorphic chart

The target chart need not be centered along the section, and the
centered chart need not be holomorphic. Its vertical Jacobian carries
the induced Dolbeault equation and the original linearized Higgs field
to the holomorphic frame.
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

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

local instance gaugeRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

namespace Centered

variable {u : SmoothSection B E P.f} (U : Centered P u) (V : ProductChart P E)
  {s : S} (hs : s ∈ U.base.source) (hv : s ∈ V.domain u)

abbrev mixedChange := U.product.transition V

include hs hv in
theorem mixed_regular : Regular (U.mixedChange V) (U.base s) := by
  have h := U.product.transition_smooth V (x := u.map s) (U.source s hs) hv
  have hn := U.product.transition_near V (x := u.map s) (U.source s hs) hv
  have e : U.product.c (u.map s) = (U.base s,0) := U.section_coord hs
  rw [e] at h hn
  have d : ContinuousAt (fun t => (t,(0:E))) (U.base s) := continuousAt_id.prodMk_nhds continuousAt_const
  exact ⟨h.of_le (by simp),(d.eventually hn).mono fun _ ht => ht.fiber⟩

include hs hv in
/-- Smoothness of the fiber Jacobian on constant vectors. -/
theorem mixed_smooth (a : E) :
    ContDiffAt ℝ ∞ (fun t => jet (U.mixedChange V) t a) (U.base s) := by
  have d := U.product.transition_smooth V (x := u.map s) (U.source s hs) hv
  have hn := U.product.transition_near V (x := u.map s) (U.source s hs) hv
  have e : U.product.c (u.map s) = (U.base s,0) := U.section_coord hs
  rw [e] at d hn
  have g : ContDiffAt ℝ ∞ (fun t => (t,(0:E))) (U.base s) :=
    contDiffAt_id.prodMk contDiffAt_const
  have f : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (U.mixedChange V) (t,0) (0,a)) (U.base s) :=
    ((d.fderiv_right (m := ∞) (by simp)).comp (U.base s) g).clm_apply contDiffAt_const
  apply f.congr_of_eventuallyEq
  filter_upwards [g.continuousAt.eventually hn] with t ht
  exact (vertical_eq ht a).symm

include hs hv in
theorem mixed_germ :
    ∀ᶠ z in 𝓝 (0:E),
      (U.base s,z) ∈ U.total.target ∧
      (V.d s,U.mixedChange V (U.base s,z)) ∈ V.c.target ∧
      V.c.symm (V.d s,U.mixedChange V (U.base s,z)) = U.total.symm (U.base s,z) ∧
      FiberChange P U.base U.base.symm U.product.g V.g (U.mixedChange V)
        (U.base s) z (U.total.symm (U.base s,z)) := by
  have h : U.total.symm (U.base s,0) ∈ V.c.source := by
    rw [U.inverse hs]
    exact hv
  have k : ContinuousAt (fun z : E => (U.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [k.eventually (U.total.open_target.mem_nhds (U.target hs)),
    ((U.total.symm.continuousAt (U.target hs)).comp k).eventually (V.c.open_source.mem_nhds h)]
    with z hz hz'
  have hπ : P.f (U.total.symm (U.base s,z)) = s :=
    (U.product.projection (y := (U.base s,z)) hz).trans (U.base.left_inv hs)
  have e : (V.d s,U.mixedChange V (U.base s,z)) = V.c (U.total.symm (U.base s,z)) :=
    Prod.ext ((congrArg V.d hπ.symm).trans (V.over _ hz').2.symm) rfl
  exact ⟨hz, e.symm ▸ V.c.map_source hz', (congrArg V.c.symm e).trans (V.c.left_inv hz'),
    (U.product.fiber_change V (y := (U.base s,z)) hz hz').1⟩

include hs hv in
theorem mixed_frame (a : P.T10 (u.map s)) :
    jet (U.mixedChange V) (U.base s) (U.product.frame (U.source s hs) a) = V.frame hv a := by
  have h := (U.mixed_germ V hs hv).self_of_nhds.2.2.2
  have e := h.vertical
  rw [U.inverse hs] at e
  exact (e a).symm

variable (O : Operators P)
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P O.D)) (hC : C.toCover.Smooth) (i : X)
    (hi : s ∈ (C.product hC i).domain u)

local notation "W" => C.product hC i
local notation "T" => U.mixedChange W

include hs hi in
theorem mixed_dbar_germ (v : B) :
    fiber (dbar T v) (U.base s) =ᶠ[𝓝 (0:E)]
      -fiber (act (part01 (U.data O).H v) T) (U.base s) := by
  let w := Linearization.baseD U.base.symm (U.base s) v
  let b := (W).baseFrame ((W).in_base hi) w
  have hb : Linearization.baseD (W).d.symm ((W).d s) b = w :=
    (W).base_left ((W).in_base hi) w
  filter_upwards [U.mixed_germ W hs hi] with z hz
  obtain ⟨hy,hy',ek,h⟩ := hz
  have e := C.canonical hC i hy' b
  change readCoord (fiberComponentD B E (W).g ((W).c.symm ((W).d s,T (U.base s,z))))
    (representative P O.A O.D false _ (Linearization.baseD (W).d.symm ((W).d s) b)) = 0 at e
  rw [ek,hb,h.read _ false v (representative_projection O.A O.D false _)] at e
  change dbar T v (U.base s,z) = - fderiv ℝ T (U.base s,z) (0,part01 (U.data O).H v (U.base s,z))
  rw [vertical_eq h.rel, U.part01_eq O hy]
  exact eq_neg_of_add_eq_zero_left e

include hs hi in
theorem mixed_dbar (ha : (U.data O).AdaptedAt (U.base s))
    (hu : IsHiggsSection P u O.D O.θ) (v : B) (a : E) :
    dbarEnd (jet T) v (U.base s) a =
      jet T (U.base s) (matrix01 (U.data O).chern v (U.base s) a) := by
  have hT := U.mixed_regular W hs hi
  have hx : part01 (U.data O).H v (U.base s,0) = 0 := by
    rw [U.part01_eq O (U.target hs)]
    have h := intrinsic_eq_defect P u O.A O.D
      (U.product.adapted (u := u) (s := s) (U.source s hs)) false v
    have e : intrinsic P u O.A O.D false U.base.symm U.product.g v (U.base s) = 0 := by
      unfold intrinsic
      rw [U.base.left_inv hs]
      simp [(isHiggsSection_iff P u O.D O.θ).mp hu |>.1,readCoord]
    change intrinsic P u O.A O.D false U.base.symm U.product.g v (U.base s) =
      defect false (U.horizontal O false v) (U.product.localGraph u) v (U.base s) at h
    have hz : U.product.localGraph u (U.base s) = 0 := (U.graph_zero hs).eq_of_nhds
    rw [e,defect,hz,delta_congr (U.graph_zero hs)] at h
    simpa [delta,splitC,NzLean.ComplexGeometry.AssociatedBundle.coeff01] using h.symm
  rw [Chart.chern,induced_dbar ha.hreg,← vertical_dbar hT,
      (U.mixed_dbar_germ hs O C hC i hi v).fderiv_eq,fderiv_neg,
      neg_apply,vertical_act (part01_regular ha.hreg v) hT hx]
  simp only [Pi.neg_apply,lin,neg_apply,map_neg]

variable (hθ : (Graphs.realHiggs P O.θ).Integrable C.toCover)
    (hu : IsHiggsSection P u O.D O.θ)

local notation "Z" => C.higgsCharts hC u hθ

include hs hi in
theorem mixed_theta_germ (b : B) :
    (fun z => C.higgsCoeff hC i O.θ ((W).d s, T (U.base s,z))
      ((W).baseFrame ((W).in_base hi) b)) =ᶠ[𝓝 (0:E)]
      fiber (act ((U.data O).T (U.product.baseFrame hs b)) T) (U.base s) := by
  have hw : Linearization.baseD (W).d.symm ((W).d s) ((W).baseFrame ((W).in_base hi) b) = b :=
    (W).base_left ((W).in_base hi) b
  have hd : U.direction (U.base s) (U.product.baseFrame hs b) = b :=
    (U.direction_eq (U.target hs) _).trans (U.product.base_left hs b)
  filter_upwards [U.mixed_germ W hs hi] with z hz
  obtain ⟨hy,hy',ek,h⟩ := hz
  rw [C.expression hC i hy']
  change readCoord (fiberComponentD B E (W).g ((W).c.symm ((W).d s,T (U.base s,z))))
    (O.θ.field _ (Linearization.baseD (W).d.symm ((W).d s) ((W).baseFrame ((W).in_base hi) b))).val =
    fderiv ℝ T (U.base s,z) (0,(U.data O).T (U.product.baseFrame hs b) (U.base s,z))
  rw [ek,hw,vertical_eq h.rel,U.theta_eq O hy]
  simp only [hd]
  exact h.vertical _

include hs hi hu in
theorem mixed_theta_matrix (ha : (U.data O).AdaptedAt (U.base s)) (b : B) (a : E) :
    (Z).matrix i ((W).baseFrame ((W).in_base hi) b) ((W).d s) (jet T (U.base s) a) =
      jet T (U.base s) ((U.data O).higgs (U.product.baseFrame hs b) (U.base s) a) := by
  let G := fun z => C.higgsCoeff hC i O.θ ((W).d s,z) ((W).baseFrame ((W).in_base hi) b)
  have hz : fiber T (U.base s) 0 = (Z).sectionIn i ((W).d s) := by
    change (W).g (U.total.symm (U.base s,0)) = (W).g (u.map ((W).d.symm ((W).d s)))
    rw [U.inverse hs, (W).d.left_inv ((W).in_base hi)]
  have hG : DifferentiableAt ℂ G (fiber T (U.base s) 0) := by
    have e := (U.mixed_germ W hs hi).self_of_nhds.2.1
    have d := (C.holomorphic hC i hθ e).differentiableAt two_ne_zero
    exact (d.hasFDerivAt.comp _ ((hasFDerivAt_const (𝕜 := ℂ) ((W).d s)
      (fiber T (U.base s) 0)).prodMk (hasFDerivAt_id _))).differentiableAt.clm_apply
        (differentiableAt_const _)
  have hx : (U.data O).T (U.product.baseFrame hs b) (U.base s,0) = 0 := by
    have hz' : O.θ.field (u.map s) = 0 := ((isHiggsSection_iff P u O.D O.θ).mp hu).2 s
    rw [U.theta_eq O (U.target hs),U.inverse hs,hz']
    simp [readCoord]
  have ht := U.mixed_regular W hs hi
  have eq : G ∘ fiber T (U.base s) =ᶠ[𝓝 (0:E)]
      fiber (act ((U.data O).T (U.product.baseFrame hs b)) T) (U.base s) :=
    U.mixed_theta_germ hs O C hC i hi b
  have d := (hG.hasFDerivAt.comp (0:E) ht.hol.self_of_nhds.hasFDerivAt).restrictScalars ℝ
  have de := d.fderiv.symm.trans eq.fderiv_eq
  rw [hz] at de
  exact (DFunLike.congr_fun de a).trans (vertical_act (ha.treg _) ht hx a)

include hs hi in
theorem mixed_theta_read (ha : (U.data O).AdaptedAt (U.base s))
    (b : B) (a : P.T10 (u.map s)) :
    U.product.frame (U.source s hs) ((Z).globalField hu s b a) =
      (U.data O).higgs (U.product.baseFrame hs b) (U.base s) (U.product.frame (U.source s hs) a) := by
  have h : Function.Injective (jet T (U.base s)) := by
    intro a b e
    obtain ⟨a,rfl⟩ := (U.product.frame (U.source s hs)).surjective a
    obtain ⟨b,rfl⟩ := (U.product.frame (U.source s hs)).surjective b
    rw [U.mixed_frame W hs hi, U.mixed_frame W hs hi] at e
    exact congrArg _ ((W).frame hi |>.injective e)
  apply h
  rw [← U.mixed_theta_matrix hs O C hC i hi hθ hu ha, U.mixed_frame W hs hi, U.mixed_frame W hs hi]
  exact (Z).globalField_read hu (i := i) hi b a

end Centered
end NonlinearBKNMorphism.HarmonicMetric
