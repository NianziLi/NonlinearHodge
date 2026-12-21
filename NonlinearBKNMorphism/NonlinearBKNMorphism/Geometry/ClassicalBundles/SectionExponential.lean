import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixPrincipal
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# The section chart on the principal bundle itself

Every actual local section frame gives a smooth chart on the bundle
with parameters in the base and the group model. In the exponential
atlas this is precisely the map (t,z) ↦ u(t) exp(z), with inverse
given by the fiber coordinate and the local matrix logarithm.
-/

noncomputable section
namespace NonlinearBKNMorphism.ClassicalBundles.Principal

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.ComplexGeometry.AssociatedBundle
open Set Filter
open scoped Manifold Topology ContDiff

universe u

variable {S G : ComplexManifold.{u}} [Group G.carrier] {P V : Type u}
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace V P]
    (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P V)
    (s : S.carrier) (i : Frame D s)

local notation "R" => 𝓘(ℝ,S.model)
local notation "T" => 𝓘(ℝ,G.model)
local notation "J" => 𝓘(ℝ,V)
local notation "K" => (ModelWithCorners.prod R T)
local notation "e₁" => chartAt G.model (1 : G.carrier)

local instance groupReal (G : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier :=
  Subfibrations.realAtlasOfComplex _ _

def parametrization (q : S.carrier × G.model) :=
  D.right (i.sec q.1) ((e₁).symm q.2)

def parameters (p : P) := (D.proj p,e₁ (i.coord p))

def chartDomain := i.dom ×ˢ (e₁).target

def chartImage := {p : P | D.proj p ∈ i.dom ∧ i.coord p ∈ (e₁).source}

theorem chartDomain_open : IsOpen (chartDomain D s i) :=
  i.open_dom.prod (e₁).open_target

theorem chartImage_open : IsOpen (chartImage D s i) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hn : D.proj ⁻¹' i.dom ∈ 𝓝 p :=
    (D.smoothProj p).continuousAt.preimage_mem_nhds (i.open_dom.mem_nhds hp.1)
  have h := (i.smooth_coord.continuousOn.continuousAt hn).preimage_mem_nhds
    ((e₁).open_source.mem_nhds hp.2)
  exact inter_mem hn h

theorem smooth_parametrization :
    ContMDiffOn K J ∞ (parametrization D s i) (chartDomain D s i) := by
  have d : ContMDiffOn T T ∞ (e₁).symm (e₁).target := contMDiffOn_chart_symm
  have ha : ContMDiffOn K R ∞ Prod.fst (chartDomain D s i) := contMDiff_fst.contMDiffOn
  have hb : ContMDiffOn K T ∞ Prod.snd (chartDomain D s i) := contMDiff_snd.contMDiffOn
  exact D.smoothRight.comp_contMDiffOn
    ((i.smooth_sec.comp ha (fun _ h => h.1)).prodMk (d.comp hb (fun _ h => h.2)))

theorem smooth_parameters :
    ContMDiffOn J K ∞ (parameters D s i) (chartImage D s i) := by
  have d : ContMDiffOn T T ∞ e₁ (e₁).source := contMDiffOn_chart
  have h : ContMDiffOn J T ∞ i.coord (chartImage D s i) :=
    i.smooth_coord.mono fun _ hp => hp.1
  exact D.smoothProj.contMDiffOn.prodMk (d.comp h (fun _ hp => hp.2))

def sectionChart : OpenPartialHomeomorph (S.carrier × G.model) P where
  toFun := parametrization D s i
  invFun := parameters D s i
  source := chartDomain D s i
  target := chartImage D s i
  map_source' := by
    intro q hq
    change D.proj (D.right _ _) ∈ _ ∧ i.coord (D.right _ _) ∈ _
    rw [D.over,i.over _ hq.1,i.coord_sec _ hq.1]
    exact ⟨hq.1,(e₁).map_target hq.2⟩
  map_target' := fun p hp => ⟨hp.1,(e₁).map_source hp.2⟩
  left_inv' := by
    intro q hq
    simp only [parametrization,parameters,D.over,i.over _ hq.1,i.coord_sec _ hq.1,
      (e₁).right_inv hq.2]
  right_inv' := by
    intro p hp
    simp only [parametrization,parameters,(e₁).left_inv hp.2,i.recover _ hp.1]
  open_source := chartDomain_open D s i
  open_target := chartImage_open D s i
  continuousOn_toFun := (smooth_parametrization D s i).continuousOn
  continuousOn_invFun := (smooth_parameters D s i).continuousOn

theorem sectionChart_at_identity (t : S.carrier) :
    sectionChart D s i (t,e₁ 1) = i.sec t := by
  change D.right (i.sec t) ((e₁).symm (e₁ 1)) = _
  rw [(e₁).left_inv (mem_chart_source _ _),D.right_one]

theorem sectionChart_mem :
    (s,e₁ 1) ∈ (sectionChart D s i).source :=
  ⟨i.mem,(e₁).map_source (mem_chart_source _ _)⟩

theorem sectionChart_diff :
    MDifferentiableAt K J (sectionChart D s i) (s,e₁ 1) :=
  ((smooth_parametrization D s i).contMDiffAt
    ((chartDomain_open D s i).mem_nhds (sectionChart_mem D s i))).mdifferentiableAt (by simp)

omit [IsScalarTower ℝ ℂ G.model] in
private theorem tangent_cast {x y : P} (h : x = y) (v : TangentSpace J x) :
    (show V from cast (congrArg (fun r : P => TangentSpace J r) h) v) = v := by
  subst y
  rfl

theorem chart_fiber_velocity (a : G.model) :
    mfderiv T J (fun z => sectionChart D s i (s,z)) (e₁ 1) a =
      verticalVelocity D (i.sec s) a := by
  have h₁ : (e₁).symm (e₁ 1) = 1 := (e₁).left_inv (mem_chart_source _ _)
  have h₂ : e₁ 1 ∈ (e₁).target := (e₁).map_source (mem_chart_source _ _)
  have he : HasMFDerivAt T T (e₁).symm (e₁ 1) (ContinuousLinearMap.id ℝ G.model) := by
    refine ⟨(e₁).continuousAt_symm h₂,?_⟩
    have hd : HasFDerivAt (fun z => chartAt G.model ((e₁).symm (e₁ 1)) ((e₁).symm z))
        (ContinuousLinearMap.id ℝ G.model) (e₁ 1) := by
      rw [h₁]
      refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [(e₁).open_target.mem_nhds h₂] with z hz
      exact (e₁).right_inv hz
    exact hd.hasFDerivWithinAt
  have hr : MDifferentiable T J (D.right (i.sec s)) :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  have hd := (hr _).hasMFDerivAt.comp _ he
  have eq := DFunLike.congr_fun hd.mfderiv a
  refine eq.trans ?_
  change (show V from mfderiv T J (D.right (i.sec s)) ((e₁).symm (e₁ 1)) a) = _
  rw [h₁]
  exact (tangent_cast (D.right_one _) _).symm

theorem sectionChart_velocity (v : S.model) (a : G.model) :
    mfderiv K J (sectionChart D s i) (s,e₁ 1) (v,a) = chartVelocity D s i v a := by
  let d : S.model × G.model →L[ℝ] V := mfderiv K J (sectionChart D s i) (s,e₁ 1)
  have h : d (v,0) = mfderiv R J i.sec s v := by
    have hi : HasMFDerivAt R K (fun x => (x,e₁ 1)) s
        (ContinuousLinearMap.inl ℝ S.model G.model) :=
      (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
    have hd := (sectionChart_diff D s i).hasMFDerivAt.comp s hi
    have he : sectionChart D s i ∘ (fun x => (x,e₁ 1)) = i.sec :=
      funext (sectionChart_at_identity D s i)
    have m := hd.mfderiv
    rw [he] at m
    exact (DFunLike.congr_fun m v).symm
  have k : d (0,a) = verticalVelocity D (i.sec s) a := by
    have hi : HasMFDerivAt T K (fun z => (s,z)) (e₁ 1)
        (ContinuousLinearMap.inr ℝ S.model G.model) :=
      (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
    have hd := (sectionChart_diff D s i).hasMFDerivAt.comp (e₁ 1) hi
    exact (DFunLike.congr_fun hd.mfderiv a).symm.trans (chart_fiber_velocity D s i a)
  have he : (v,a) = (v,(0:G.model)) + ((0:S.model),a) := by simp
  change d (v,a) = _
  rw [he,map_add,h,k]
  rfl

theorem sectionChart_horizontal_iff (A : PrincipalConnection D) (v : S.model) (a : G.model) :
    A.omega (i.sec s) (mfderiv K J (sectionChart D s i) (s,e₁ 1) (v,a)) = 0 ↔
      a = -sectionForm D A s i v := by
  rw [sectionChart_velocity]
  exact horizontal_iff D A s i v a

section Matrix

variable (H : ReductiveGroup) {B : ComplexManifold.{0}} {Z W : Type}
    [NormedSpace ℝ B.model] [IsScalarTower ℝ ℂ B.model]
    [NormedSpace ℝ H.manifold.model] [IsScalarTower ℝ ℂ H.manifold.model]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
    (Q : NzLean.ComplexGeometry.AssociatedBundle.Principal B H.manifold Z W)
    (b : B.carrier) (j : Frame Q b)

local notation "IB" => 𝓘(ℝ,B.model)
local notation "IH" => 𝓘(ℝ,H.manifold.model)
local notation "IZ" => 𝓘(ℝ,W)

theorem sectionChart_exp (t : B.carrier) (z : H.Lie) :
    sectionChart Q b j (t,z) = Q.right (j.sec t) (H.matrixExp z) := by
  change Q.right (j.sec t) ((H.matrixChart 1).symm z) = _
  rw [H.matrixChart_back,one_mul]

theorem sectionChart_log (p : Z) :
    (sectionChart Q b j).symm p = (Q.proj p,H.logPatch.log (H.embed (j.coord p))) := by
  let x : H.MatrixCarrier := j.coord p
  change (Q.proj p,H.matrixChart 1 x) = (Q.proj p,H.logPatch.log (H.embed x))
  rw [H.matrixChart_read,inv_one,one_mul]

theorem sectionChart_exp_mem : (b,0) ∈ (sectionChart Q b j).source := by
  have h : chartAt H.manifold.model (1 : H.manifold.carrier) 1 = 0 :=
    H.matrixChart_self 1
  rw [← h]
  exact sectionChart_mem Q b j

theorem sectionChart_exp_velocity (v : B.model) (a : H.manifold.model) :
    mfderiv (ModelWithCorners.prod IB IH) IZ (sectionChart Q b j) (b,0) (v,a) =
      chartVelocity Q b j v a := by
  have h : chartAt H.manifold.model (1 : H.manifold.carrier) 1 = 0 :=
    H.matrixChart_self 1
  rw [← h]
  exact sectionChart_velocity Q b j v a

end Matrix

end NonlinearBKNMorphism.ClassicalBundles.Principal
