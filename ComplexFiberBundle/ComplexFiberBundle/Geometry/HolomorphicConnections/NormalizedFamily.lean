import ComplexFiberBundle.Geometry.HolomorphicConnections.CompactFiberFlows
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

variable {B E Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y]

/- Proposition 2.24. Normalize an initial smooth, fiberwise holomorphic
family by actual automorphisms of the compact model. We solve equalities
of finite evaluations, so all complex and real ranks are determined by
the sample space. In particular the argument includes rank zero. -/

section Implicit
variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma solveTests {f : P × V → V} {b : P}
    (smooth : ∀ᶠ p in 𝓝 (b,(0 : V)), ContDiffAt ℝ ∞ f p)
    (der : ∀ v, fderiv ℝ f (b,0) (0,v) = v) :
    ∃ u : P → V, u b = 0 ∧ ∀ᶠ s in 𝓝 b, ContDiffAt ℝ ∞ u s ∧ f (s,u s) = f (b,0) := by
  let L := fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ P V)
  have id₀ : L (b,0) = 1 := ContinuousLinearMap.ext der
  have units : ∀ᶠ p in 𝓝 (b,(0 : V)), (L p).IsInvertible := by
    have c : ContinuousAt L (b,0) :=
      (smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const
    have h : IsUnit (L (b,0)) := id₀.symm ▸ isUnit_one
    filter_upwards [c.tendsto.eventually (Units.isOpen.eventually_mem h)] with p hp
    obtain ⟨w,hw⟩ := hp
    exact ⟨ContinuousLinearEquiv.ofUnit w,hw⟩
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  let h := smooth.self_of_nhds
  let e := units.self_of_nhds
  let u := h.implicitFunction n e
  have ub : u b = 0 := h.implicitFunction_apply_self n e
  have cu : ContDiffAt ℝ 1 u b := (h.contDiffAt_implicitFunction n e).of_le (by simp)
  let J := fun s => (s,u s)
  have lim : Tendsto J (𝓝 b) (𝓝 (b,0)) := by
    have c : ContinuousAt J b := continuousAt_id.prodMk cu.continuousAt
    simpa only [J,ub] using c.tendsto
  have eq : ∀ᶠ s in 𝓝 b, f (s,u s) = f (b,0) := h.eventually_apply_implicitFunction n e
  refine ⟨u,ub,?_⟩
  filter_upwards [lim.eventually smooth,lim.eventually units,cu.eventually (by simp),
    eventually_eventually_nhds.mpr eq] with s hs hi hu he
  have lim' : ContinuousAt J s := continuousAt_id.prodMk hu.continuousAt
  have eq' : u =ᶠ[𝓝 s] hs.implicitFunction n hi := by
    filter_upwards [he,lim'.tendsto.eventually (hs.eventually_apply_eq_iff_implicitFunction n hi)]
      with x hx hx'
    exact (hx'.mp (hx.trans he.self_of_nhds.symm)).symm
  exact ⟨(hs.contDiffAt_implicitFunction n hi).congr_of_eventuallyEq eq', he.self_of_nhds⟩

end Implicit

abbrev Params (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] := Index E Y → ℂ

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
lemma moving_basis [CompactSpace Y] [T2Space Y] [FiniteDimensional ℂ E]
    (A : ComplexAtlas E Y) (r : Samples E Y) :
    ∃ F G : Params E Y × Y → Y, Regular E F ∧ Regular E G ∧
      (∀ᶠ t in 𝓝 (0 : Params E Y), ∀ y, G (t,F (t,y)) = y ∧ F (t,G (t,y)) = y) ∧
      ∀ x u, fderiv ℂ (coordinates F x) (0,origin E x) (u,0) = (r.coords.symm u).val x := by
  let e := Pi.basisFun ℂ (Index E Y)
  let X := fun i => r.coords.symm (e i)
  let M := fun i => Classical.choice (glue A (X i))
  obtain ⟨F,G,h₁,h₂,h₃,h₄⟩ := compose_motions A X M Finset.univ.toList
  refine ⟨F,G,h₁,h₂,h₃,?_⟩
  intro x u
  rw [h₄,add_zero,← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  let L : Params E Y →ₗ[ℂ] E := (LinearMap.proj x).comp
    ((holFields E Y).subtype.comp r.coords.symm.toLinearMap)
  have eq := congrArg L (e.sum_repr u)
  rw [map_sum] at eq
  simp only [map_smul,e,Pi.basisFun_repr] at eq
  exact eq

def SmoothCorrection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [ChartedSpace E Y] (b : B) (F : B × Y → Y) : Prop :=
  (∀ x, F (b,x) = x) ∧ ∀ x,
    ∀ᶠ p in 𝓝 (b,origin E x),
      F (p.1,(chartAt E x).symm p.2) ∈ (chartAt E x).source ∧
      ContDiffAt ℝ ∞ (coordinates F x) p ∧
      DifferentiableAt ℂ (fun w => coordinates F x (p.1,w)) p.2

variable [FiniteDimensional ℂ E]

lemma smoothCoordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] {F : V × Y → Y}
    (hf : Regular E F) (x : Y) :
    ∀ᶠ p in 𝓝 ((0 : V),origin E x), ContDiffAt ℝ ∞ (coordinates F x) p := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨U,hU,oU,zU⟩ := mem_nhds_iff.mp (hf.2 x)
  have hol : DifferentiableOn ℂ (coordinates F x) U :=
    fun _ hz => (hU hz).2.differentiableWithinAt
  have h := differentiableOn_contDiffOn_complex oU hol
  filter_upwards [oU.eventually_mem zU] with p hp
  exact (h.contDiffAt (oU.mem_nhds hp)).restrict_scalars ℝ

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
lemma correct {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {F : V × Y → Y} (hf : Regular E F) {b : B} {u : B → V}
    (ub : u b = 0) (hu : ∀ᶠ s in 𝓝 b, ContDiffAt ℝ ∞ u s) :
    SmoothCorrection E b (fun p => F (u p.1,p.2)) := by
  refine ⟨fun x => by simp only [ub,hf.1],?_⟩
  intro x
  let J := fun p : B × E => (u p.1,p.2)
  have lim : Tendsto J (𝓝 (b,origin E x)) (𝓝 (0,origin E x)) := by
    have c : ContinuousAt J (b,origin E x) :=
      (hu.self_of_nhds.continuousAt.comp (x := (b,origin E x)) continuousAt_fst).prodMk
        continuousAt_snd
    simpa only [J,ub] using c.tendsto
  filter_upwards [lim.eventually (hf.2 x),lim.eventually (smoothCoordinates hf x),
    continuousAt_fst.tendsto.eventually hu] with p hp hd hs
  have hJ : ContDiffAt ℝ ∞ J p :=
    (hs.comp p contDiffAt_fst).prodMk contDiffAt_snd
  have h₁ : DifferentiableAt ℂ (fun w => (u p.1,w)) p.2 :=
    (hasFDerivAt_prodMk_right _ _).differentiableAt
  exact ⟨hp.1,hd.comp p hJ,hp.2.comp p.2 h₁⟩

/-- Near the central fiber both the original family and the correction are
written in the same chart of the model. -/
def adjusted {b : B} (H : Family B E Y b) (R : B × Y → Y) (x : Y) (p : B × E) :=
  H.F x (p.1,coordinates R x p)

omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ B] in
lemma adjusted_regular {b : B} (H : Family B E Y b) {R : B × Y → Y} (h : SmoothCorrection E b R)
    (x : Y) :
    ∀ᶠ p in 𝓝 (b,origin E x), ContDiffAt ℝ ∞ (adjusted H R x) p ∧
      DifferentiableAt ℂ (fun w => adjusted H R x (p.1,w)) p.2 := by
  let J := fun p : B × E => (p.1,coordinates R x p)
  have lim : Tendsto J (𝓝 (b,origin E x)) (𝓝 (b,origin E x)) := by
    have c : ContinuousAt J (b,origin E x) :=
      continuousAt_fst.prodMk (h.2 x).self_of_nhds.2.1.continuousAt
    have eq : J (b,origin E x) = (b,origin E x) := by
      unfold J coordinates
      rw [back_origin,h.1]
      rfl
    simpa only [eq] using c.tendsto
  filter_upwards [h.2 x,lim.eventually (H.reg x)] with p hp hq
  have w := hq.2.comp p.2 (f := fun w => coordinates R x (p.1,w)) hp.2.2
  exact ⟨hq.1.comp p (contDiffAt_fst.prodMk hp.2.1),w⟩

omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ B] in
lemma adjusted_base {b : B} (H : Family B E Y b) {R : B × Y → Y} (h : SmoothCorrection E b R)
    (x : Y) :
    ∀ᶠ z in 𝓝 (origin E x), adjusted H R x (b,z) = H.F x (b,z) := by
  filter_upwards [(chartAt E x).open_target.eventually_mem
    ((chartAt E x).map_source (mem_chart_source E x))] with z hz
  unfold adjusted coordinates
  rw [h.1,(chartAt E x).right_inv hz]

def evaluations {b : B} (H : Family B E Y b) (r : Samples E Y)
    (q : Index E Y → E →L[ℂ] ℂ) (F : Params E Y × Y → Y)
    (p : B × Params E Y) (i : Index E Y) :=
  let x := r.point i
  q i (H.F x (p.1,coordinates F x (p.2,origin E x)))

omit [IsScalarTower ℝ ℂ B] in
lemma smoothEvaluations {b : B} (H : Family B E Y b) (r : Samples E Y)
    (q : Index E Y → E →L[ℂ] ℂ) {F : Params E Y × Y → Y} (hf : Regular E F) :
    ∀ᶠ p in 𝓝 (b,(0 : Params E Y)), ContDiffAt ℝ ∞ (evaluations H r q F) p := by
  simp only [contDiffAt_pi]
  apply eventually_all.mpr
  intro i
  let x := r.point i
  let J := fun p : B × Params E Y => (p.2,origin E x)
  let K := fun p : B × Params E Y => (p.1,coordinates F x (J p))
  have hj : ContDiff ℝ ∞ J := contDiff_snd.prodMk contDiff_const
  have lim : Tendsto J (𝓝 (b,0)) (𝓝 (0,origin E x)) := hj.continuous.tendsto (b,0)
  have hs := lim.eventually (smoothCoordinates hf x)
  have limK : Tendsto K (𝓝 (b,0)) (𝓝 (b,origin E x)) := by
    have e : K (b,0) = (b,origin E x) := by simp only [K,J,coordinates_zero hf]
    have c : ContinuousAt K (b,0) :=
      continuousAt_fst.prodMk (hs.self_of_nhds.continuousAt.comp
        (f := J) hj.continuous.continuousAt)
    simpa only [e] using c.tendsto
  filter_upwards [hs,limK.eventually (H.reg x)] with p hp hk
  have ck : ContDiffAt ℝ ∞ K p :=
    contDiffAt_fst.prodMk (hp.comp p hj.contDiffAt)
  have w := ((q i).restrictScalars ℝ).contDiff.contDiffAt (x := H.F x (K p)) (n := ∞)
  exact w.comp p (hk.1.comp p ck)

omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ E] in
lemma derivativeEvaluations {b : B} (H : Family B E Y b) (r : Samples E Y)
    (q : Index E Y → E →L[ℂ] ℂ) {F : Params E Y × Y → Y} (hf : Regular E F)
    (der : ∀ x u, fderiv ℂ (coordinates F x) (0,origin E x) (u,0) = (r.coords.symm u).val x)
    (dual : ∀ i v, q i (fderiv ℂ (fun z => H.F (r.point i) (b,z))
      (origin E (r.point i)) v) = r.cov i v)
    (smooth : ContDiffAt ℝ ∞ (evaluations H r q F) (b,0))
    (u : Params E Y) : fderiv ℝ (evaluations H r q F) (b,0) (0,u) = u := by
  let L := evaluations H r q F
  have h := (smooth.differentiableAt (by simp)).hasFDerivAt.comp (0 : Params E Y)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) b 0)
  funext i
  let x := r.point i
  let Hx := fun z => H.F x (b,z)
  let J := fun v : Params E Y => coordinates F x (v,origin E x)
  have hj := (hf.2 x).self_of_nhds.2.hasFDerivAt.comp (0 : Params E Y)
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) 0 (origin E x))
  have e : J 0 = origin E x := coordinates_zero hf x
  have hh : DifferentiableAt ℂ Hx (J 0) := by rw [e]; exact (H.reg x).self_of_nhds.2
  have w₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).hasFDerivAt.comp _ h
  have w₂ := (q i).hasFDerivAt.comp _ (hh.hasFDerivAt.comp _ hj)
  have eq := DFunLike.congr_fun (w₁.unique (w₂.restrictScalars ℝ)) u
  change fderiv ℝ L (b,0) (0,u) i = q i (fderiv ℂ Hx (J 0)
    (fderiv ℂ (coordinates F x) (0,origin E x) (u,0))) at eq
  refine eq.trans ?_
  rw [der,e]
  exact (dual i _).trans ((r.formula _ i).symm.trans (congrFun (r.coords.apply_symm_apply u) i))

/-- The smooth correction has local coordinates at every point of the
whole fiber for parameters sufficiently close to the center. -/
def SliceMaps (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [ChartedSpace E Y] (F : B × Y → Y) (s : B) : Prop :=
  ∀ y, ∃ a : Y, y ∈ (chartAt E a).source ∧ F (s,y) ∈ (chartAt E a).source ∧
    ContinuousAt F (s,y) ∧ ContDiffAt ℝ ∞ (coordinates F a) (s,chartAt E a y) ∧
    DifferentiableAt ℂ (fun w => coordinates F a (s,w)) (chartAt E a y)

omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
lemma sliceMaps [CompactSpace Y] {R : B × Y → Y} {b : B} (h : SmoothCorrection E b R) :
    ∀ᶠ s in 𝓝 b, SliceMaps E R s := by
  have localMap (x : Y) : ∀ᶠ p in 𝓝 (b,x), p.2 ∈ (chartAt E x).source ∧
      R p ∈ (chartAt E x).source ∧
      ContDiffAt ℝ ∞ (coordinates R x) (p.1,chartAt E x p.2) ∧
      DifferentiableAt ℂ (fun w => coordinates R x (p.1,w)) (chartAt E x p.2) := by
    have j : ContinuousAt (fun p : B × Y => (p.1,chartAt E x p.2)) (b,x) :=
      continuousAt_fst.prodMk (((chartAt E x).continuousAt (mem_chart_source E x)).comp
        (x := (b,x)) continuousAt_snd)
    filter_upwards [continuousAt_snd.tendsto.eventually
      ((chartAt E x).open_source.eventually_mem (mem_chart_source E x)),
      j.tendsto.eventually (h.2 x)] with p hp hq
    have hv := hq.1
    simp only [(chartAt E x).left_inv hp] at hv
    exact ⟨hp,hv,hq.2⟩
  let P := fun (s : B) (y : Y) => ∃ a : Y, y ∈ (chartAt E a).source ∧
    R (s,y) ∈ (chartAt E a).source ∧ ContinuousAt R (s,y) ∧
    ContDiffAt ℝ ∞ (coordinates R a) (s,chartAt E a y) ∧
    DifferentiableAt ℂ (fun w => coordinates R a (s,w)) (chartAt E a y)
  have ev : ∀ᶠ s in 𝓝 b, ∀ y ∈ univ, P s y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    let J := fun p : B × Y => (p.1,chartAt E x p.2)
    filter_upwards [eventually_eventually_nhds.mpr (localMap x)] with p hp
    have now := hp.self_of_nhds
    refine ⟨x,now.1,now.2.1,?_,now.2.2⟩
    have j : ContinuousAt J p := continuousAt_fst.prodMk
      (((chartAt E x).continuousAt now.1).comp (x := p) continuousAt_snd)
    have c : ContinuousAt (coordinates R x ∘ J) p := now.2.2.1.continuousAt.comp (f := J) j
    have eq : R =ᶠ[𝓝 p] (chartAt E x).symm ∘ coordinates R x ∘ J := by
      filter_upwards [hp] with u hu
      simp only [J,Function.comp_apply,coordinates,(chartAt E x).left_inv hu.1,
        (chartAt E x).left_inv hu.2.1]
    have target : (coordinates R x ∘ J) p ∈ (chartAt E x).target := by
      simp only [J,Function.comp_apply,coordinates,(chartAt E x).left_inv now.1]
      exact (chartAt E x).map_source now.2.1
    exact (((chartAt E x).symm.continuousAt target).comp c).congr_of_eventuallyEq eq
  exact ev.mono fun s hs y => hs y (mem_univ _)

/-- Normalize all the chosen scalar evaluations by a smooth family of
biholomorphisms R of Y, with smooth inverse S. Their existence is obtained
from flow composition and the real implicit function theorem. Whenever an
adjusted family is represented in the specified sampled projection charts,
the finite normalization criterion gives the joint complex derivative.
This is the normalization step for Proposition 2.24. -/
theorem normalizedFamily [FiniteDimensional ℂ B] [CompactSpace Y] [T2Space Y]
    (A : ComplexAtlas E Y) (b : B) (H : Family B E Y b) :
    ∃ (r : Samples E Y) (q : Index E Y → E →L[ℂ] ℂ) (R S : B × Y → Y),
      (∀ i v, q i (fderiv ℂ (fun z => H.F (r.point i) (b,z))
        (origin E (r.point i)) v) = r.cov i v) ∧
      SmoothCorrection E b R ∧ SmoothCorrection E b S ∧
      ∀ᶠ s in 𝓝 b, SliceMaps E R s ∧ SliceMaps E S s ∧
        (∀ y, S (s,R (s,y)) = y ∧ R (s,S (s,y)) = y) ∧
        (∀ i, q i (adjusted H R (r.point i) (s,origin E (r.point i))) =
          q i (H.F (r.point i) (b,origin E (r.point i)))) ∧
        (∀ H' : Family B E Y s,
          (∀ i, H'.F (r.point i) =ᶠ[𝓝 (s,origin E (r.point i))] adjusted H R (r.point i)) →
          ∀ a, DifferentiableAt ℂ (H'.F a) (s,origin E a)) := by
  let := FiniteDimensional.completeSpace ℂ B
  obtain ⟨r,q,dual,criterion⟩ := finiteNormalization A b H
  obtain ⟨F,G,hf,hg,inv,der⟩ := moving_basis A r
  have sm := smoothEvaluations H r q hf
  obtain ⟨u,ub,hu⟩ := solveTests sm (derivativeEvaluations H r q hf der dual sm.self_of_nhds)
  let R := fun p : B × Y => F (u p.1,p.2)
  let S := fun p : B × Y => G (u p.1,p.2)
  have smooth := hu.mono fun _ h => h.1
  have hr : SmoothCorrection E b R := correct hf ub smooth
  have hs : SmoothCorrection E b S := correct hg ub smooth
  refine ⟨r,q,R,S,dual,hr,hs,?_⟩
  have lim : Tendsto u (𝓝 b) (𝓝 0) := by
    simpa only [ub] using smooth.self_of_nhds.continuousAt.tendsto
  let K := fun i => adjusted H R (r.point i)
  have hK := criterion K (fun i => adjusted_regular H hr (r.point i))
    (fun i => adjusted_base H hr (r.point i))
  have eq : ∀ᶠ s in 𝓝 b, ∀ i, q i (K i (s,origin E (r.point i))) =
      q i (H.F (r.point i) (b,origin E (r.point i))) := by
    filter_upwards [hu] with s h
    intro i
    have e := congrFun h.2 i
    simp only [evaluations,coordinates_zero hf] at e
    exact e
  filter_upwards [sliceMaps hr,sliceMaps hs,lim.eventually inv,hK,
    eventually_eventually_nhds.mpr eq] with s a₁ a₂ a₃ a₄ a₅
  refine ⟨a₁,a₂,a₃,a₅.self_of_nhds,?_⟩
  intro H' hp
  refine a₄ H' hp ?_
  intro i
  exact (differentiableAt_const _).congr_of_eventuallyEq (a₅.mono fun _ h => h i)

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
