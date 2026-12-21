import NonlinearBKNMorphism.Geometry.ClassicalBundles.SectionExponential

/-!
# The principal product and its Maurer–Cartan connection

The model is the given complex manifold times the actual matrix group.
Because the preferred charts are left translates of the exponential,
the Maurer–Cartan form reads the second tangent component. Its smoothness
in fixed chart coordinates requires differentiating the chart changes.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open Set Filter
open scoped Manifold ContDiff Topology

variable (G : ReductiveGroup) (S : ComplexManifold.{0})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

local instance groupRealSpace (G : ReductiveGroup) : NormedSpace ℝ G.manifold.model :=
  inferInstanceAs (NormedSpace ℝ G.Lie)
local instance groupRealTower (G : ReductiveGroup) : IsScalarTower ℝ ℂ G.manifold.model :=
  inferInstanceAs (IsScalarTower ℝ ℂ G.Lie)
local instance realBase (S : ComplexManifold.{0}) [NormedSpace ℝ S.model]
    [IsScalarTower ℝ ℂ S.model] : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier :=
  Subfibrations.realAtlasOfComplex _ _

local notation "R" => 𝓘(ℝ,S.model)
local notation "T" => 𝓘(ℝ,G.Lie)
local notation "M" => (S.model × G.Lie)
local notation "I" => 𝓘(ℝ,S.model × G.Lie)
local notation "X" => (S.carrier × G.MatrixCarrier)

local instance prodGroupChart : ChartedSpace (G.Lie × G.Lie)
    (G.MatrixCarrier × G.MatrixCarrier) :=
  prodChartedSpace G.Lie G.MatrixCarrier G.Lie G.MatrixCarrier

instance productChart : ChartedSpace M X :=
  prodChartedSpace S.model S.carrier G.Lie G.MatrixCarrier

instance realMatrix : IsManifold T ∞ G.MatrixCarrier :=
  Subfibrations.realAtlasOfComplex _ _

theorem smooth_matrix_mul : ContMDiff (ModelWithCorners.prod T T) T ∞
    (fun p : G.MatrixCarrier × G.MatrixCarrier => p.1 * p.2) := by
  rw [← modelWithCornersSelf_prod]
  have hu := G.matrixMul_holomorphic
  rw [← modelWithCornersSelf_prod] at hu
  let _ : IsManifold 𝓘(ℂ,G.Lie × G.Lie) 1 (G.MatrixCarrier × G.MatrixCarrier) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := 𝓘(ℂ,G.Lie)) (I' := 𝓘(ℂ,G.Lie)) G.MatrixCarrier G.MatrixCarrier
  exact Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth hu)

theorem smooth_matrix_inv : ContMDiff T T ∞ (fun x : G.MatrixCarrier => x⁻¹) :=
  Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth G.matrixInv_holomorphic)

def productBundle : Principal S G.manifold X M where
  smoothTotal := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := R) (I' := T) S.carrier G.MatrixCarrier
  holMul := G.matrixMul_holomorphic
  holInv := G.matrixInv_holomorphic
  proj := Prod.fst
  right x h := (x.1,x.2 * (show G.MatrixCarrier from h))
  smoothProj := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  smoothRight := by
    change ContMDiff (ModelWithCorners.prod I T) I ∞
      (fun p : X × G.MatrixCarrier => (p.1.1,p.1.2 * p.2))
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_fst.comp contMDiff_fst).prodMk (G.smooth_matrix_mul.comp
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
  right_one p := Prod.ext rfl (mul_one p.2)
  right_mul p g h := Prod.ext rfl (mul_assoc p.2 g h)
  over _ _ := rfl
  charts s := by
    refine ⟨⟨univ,isOpen_univ,mem_univ s,fun t => (t,1),Prod.snd,?_,?_,
      fun _ _ => rfl,fun _ _ g => one_mul g,fun p _ => Prod.ext rfl (one_mul p.2)⟩⟩
    · rw [modelWithCornersSelf_prod]
      exact (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    · change ContMDiffOn I T ∞ (Prod.snd : X → G.MatrixCarrier) _
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd.contMDiffOn

theorem left_D (x y : G.MatrixCarrier) :
    HasMFDerivAt T T (fun z => x * z) y (ContinuousLinearMap.id ℝ G.Lie) := by
  let e := G.matrixChart y
  have he : e y ∈ e.target := e.map_source (G.matrixChart_mem _)
  have eq : (fun z => G.matrixChart (x*y) (x * e.symm z)) =ᶠ[𝓝 (e y)] id := by
    filter_upwards [e.open_target.mem_nhds he] with z hz
    rw [matrixChart_read,mul_inv_rev,mul_assoc,inv_mul_cancel_left,← matrixChart_read]
    exact e.right_inv hz
  exact ⟨(continuous_const.mul continuous_id).continuousAt,
    ((hasFDerivAt_id (e y)).congr_of_eventuallyEq eq).hasFDerivWithinAt⟩

theorem right_D (x g : G.MatrixCarrier) (a : G.Lie) :
    mfderiv T T (fun z => z * g) x a =
      mfderiv T T (fun z => g⁻¹ * z * g) (1 : G.MatrixCarrier) a := by
  let c := fun z => g⁻¹ * z * g
  let r := fun z => z * g
  have dr : MDifferentiable T T r :=
    (G.smooth_matrix_mul.mdifferentiable (by simp)).comp
      (mdifferentiable_id.prodMk mdifferentiable_const)
  have dc : MDifferentiable T T c := dr.comp (fun z => (G.left_D g⁻¹ z).mdifferentiableAt)
  have he : r ∘ (fun z => x * z) = (fun z => x*g*z) ∘ c := by
    funext z
    simp [r,c,mul_assoc]
  have h := DFunLike.congr_fun ((dr _).hasMFDerivAt.comp 1 (G.left_D x 1)).mfderiv a
  rw [he] at h
  have h' := DFunLike.congr_fun
    ((G.left_D (x*g) _).comp 1 (dc 1).hasMFDerivAt).mfderiv a
  have e : mfderiv T T r (x*1) a = mfderiv T T c 1 a := h.symm.trans h'
  rw [mul_one] at e
  exact e

omit [IsScalarTower ℝ ℂ S.model] in
theorem projection_smooth : ContMDiff I T ∞ (Prod.snd : X → G.MatrixCarrier) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

local notation "A" => (Slot G.n → ℂ)

def fiberPlot (p : X) (z : M) := ((chartAt M p).symm z).2

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem fiberPlot_diff (p : X) : Differentiable ℂ (G.embed ∘ G.fiberPlot S p) :=
  (G.embed_chart_back p.2).comp differentiable_snd

def comparePlot (p : X) (z : M × M) : G.Lie :=
  G.matrixChart (G.fiberPlot S p z.1) (G.fiberPlot S p z.2)

theorem comparePlot_smooth (p : X) (z : M) :
    ContDiffAt ℝ ∞ (G.comparePlot S p) (z,z) := by
  let q := G.fiberPlot S p
  let w := fun x : M × M =>
    G.ambientMul (G.swapBlocks (G.embed (q x.1))) (G.embed (q x.2))
  have he : w (z,z) = G.embed 1 := by
    change G.ambientMul (G.swapBlocks (G.embed (q z))) (G.embed (q z)) = _
    rw [← embed_inv,← embed_mul,inv_mul_cancel]
  have hd := G.fiberPlot_diff S p
  have hw : Differentiable ℂ w :=
    (G.ambientMul.differentiable.comp
      (G.swapBlocks.differentiable.comp (hd.comp differentiable_fst))).clm_apply
        (hd.comp differentiable_snd)
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
    hw.differentiableOn (z,z) (mem_univ _)
  have hl : AnalyticAt ℂ G.logPatch.log (w (z,z)) := by
    rw [he]
    exact G.logPatch.analytic _ G.logPatch.unit
  have heq : G.comparePlot S p = G.logPatch.log ∘ w := by
    funext u
    rw [comparePlot,matrixChart_read,embed_mul,embed_inv]
    rfl
  rw [heq]
  exact (hl.comp ha).contDiffAt.restrict_scalars ℝ

def fiberDerivative (p : X) (z : M) : M →L[ℝ] G.Lie :=
  (fderiv ℝ (G.comparePlot S p) (z,z)).comp
    (ContinuousLinearMap.inr ℝ M M)

theorem fiberDerivative_smooth (p : X) : ContDiff ℝ ∞ (G.fiberDerivative S p) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have h := (G.comparePlot_smooth S p z).fderiv_right (m := ∞) (by simp)
  have hd : ContDiffAt ℝ ∞ (fun x : M => (x,x)) z := contDiffAt_id.prodMk contDiffAt_id
  exact (h.comp (f := fun x : M => (x,x)) z hd).clm_comp contDiffAt_const

theorem fiberPlot_D (p : X) (z : M) (hz : z ∈ (chartAt M p).target) :
    HasMFDerivAt I T (G.fiberPlot S p) z (G.fiberDerivative S p z) := by
  have hi : HasFDerivAt (fun w : M => (z,w)) (ContinuousLinearMap.inr ℝ M M) z :=
    (hasFDerivAt_const z z).prodMk (hasFDerivAt_id z)
  refine ⟨(continuous_snd.continuousAt.comp ((chartAt M p).continuousAt_symm hz)),?_⟩
  exact (((G.comparePlot_smooth S p z).differentiableAt
    (by simp)).hasFDerivAt.comp z hi).hasFDerivWithinAt

def productOmega (p : X) : TangentSpace I p →L[ℝ] G.manifold.model :=
  mfderiv I T (Prod.snd : X → G.MatrixCarrier) p

theorem productOmega_smooth (p : X) :
    ContDiffOn ℝ ∞ (fun z => ((G.productOmega S ((chartAt M p).symm z)).comp
      (mfderiv I I (chartAt M p).symm z) : M →L[ℝ] G.manifold.model)) (chartAt M p).target := by
  let _ : IsManifold I ∞ X := (G.productBundle S).smoothTotal
  refine (G.fiberDerivative_smooth S p).contDiffOn.congr ?_
  intro z hz
  have ha : MDifferentiableAt I I (chartAt M p).symm z :=
    (mdifferentiable_chart p).mdifferentiableAt_symm hz
  have hb := (G.projection_smooth S).mdifferentiable (by simp) ((chartAt M p).symm z)
  exact (mfderiv_comp z hb ha).symm.trans (G.fiberPlot_D S p z hz).mfderiv

omit [IsScalarTower ℝ ℂ S.model] in
private theorem transport_tangent {x y : X} (h : x = y) (v : TangentSpace I x) :
    (show M from cast (congrArg (fun r : X => TangentSpace I r) h) v) = v := by
  subst y
  rfl

theorem product_reproduces (p : X) (a : G.manifold.model) :
    G.productOmega S p (verticalVelocity (G.productBundle S) p a) = a := by
  let D := G.productBundle S
  let r : G.MatrixCarrier → X := D.right p
  have h : MDifferentiable T I r :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  have e : (Prod.snd : X → G.MatrixCarrier) ∘ r = (fun x => p.2 * x) := rfl
  have hq := (G.projection_smooth S).mdifferentiable (by simp)
  have hd := mfderiv_comp (1 : G.MatrixCarrier) (hq (r 1)) (h 1)
  rw [e,(G.left_D p.2 1).mfderiv] at hd
  have hv : verticalVelocity D p a = (show M from mfderiv T I r 1 a) :=
    transport_tangent G S (D.right_one p) _
  have hp : G.productOmega S p = (show M →L[ℝ] G.Lie from
      mfderiv I T (Prod.snd : X → G.MatrixCarrier) (D.right p 1)) := by
    rw [D.right_one]
    rfl
  rw [hv,hp]
  exact DFunLike.congr_fun hd.symm a

theorem product_equivariant (p : X) (g : G.manifold.carrier) (v : TangentSpace I p) :
    let D := G.productBundle S
    G.productOmega S (D.right p g) (mfderiv I I (fun x => D.right x g) p v) =
      mfderiv T T (fun k : G.MatrixCarrier => (show G.MatrixCarrier from g)⁻¹ * k *
        (show G.MatrixCarrier from g)) (1 : G.MatrixCarrier) (G.productOmega S p v) := by
  let D := G.productBundle S
  let a : G.MatrixCarrier := g
  let r := fun x : G.MatrixCarrier => x * a
  let F := fun x => D.right x g
  have h : MDifferentiable I I F :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_id.prodMk mdifferentiable_const)
  have hr : MDifferentiable T T r :=
    (G.smooth_matrix_mul.mdifferentiable (by simp)).comp
      (mdifferentiable_id.prodMk mdifferentiable_const)
  have hq := (G.projection_smooth S).mdifferentiable (by simp)
  have e₁ := DFunLike.congr_fun (mfderiv_comp p (hq (F p)) (h p)) v
  have e₂ := DFunLike.congr_fun (mfderiv_comp p (hr p.2) (hq p)) v
  exact (e₁.symm.trans e₂).trans (G.right_D p.2 a (G.productOmega S p v))

def productConnection : PrincipalConnection (G.productBundle S) where
  omega := G.productOmega S
  smooth := G.productOmega_smooth S
  reproduces := G.product_reproduces S
  equivariant := G.product_equivariant S

/-- The section frame determined by any smooth map into the group. -/
def productFrame (u : S.carrier → G.MatrixCarrier) (hu : ContMDiff R T ∞ u)
    (s : S.carrier) : Frame (G.productBundle S) s where
  dom := univ
  open_dom := isOpen_univ
  mem := mem_univ _
  sec t := (t,u t)
  coord p := (u p.1)⁻¹ * p.2
  smooth_sec := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_id.prodMk hu).contMDiffOn
  smooth_coord := by
    change ContMDiffOn I T ∞ (fun p : X => (u p.1)⁻¹ * p.2) _
    rw [modelWithCornersSelf_prod]
    exact (G.smooth_matrix_mul.comp
      ((G.smooth_matrix_inv.comp (hu.comp contMDiff_fst)).prodMk contMDiff_snd)).contMDiffOn
  over _ _ := rfl
  coord_sec t _ g := inv_mul_cancel_left (u t) g
  recover p _ := Prod.ext rfl (mul_inv_cancel_left (u p.1) p.2)

/-- In the left-translated tangent frame the connection pulled back along
the graph of u is exactly the logarithmic derivative of u. -/
theorem product_sectionForm (u : S.carrier → G.MatrixCarrier) (hu : ContMDiff R T ∞ u)
    (s : S.carrier) (v : S.model) :
    sectionForm (G.productBundle S) (G.productConnection S) s (G.productFrame S u hu s) v =
      mfderiv R T u s v := by
  let j := G.productFrame S u hu s
  have hs : MDifferentiableAt R I j.sec s :=
    (j.smooth_sec.contMDiffAt (j.open_dom.mem_nhds j.mem)).mdifferentiableAt (by simp)
  have hq := (G.projection_smooth S).mdifferentiable (by simp) (j.sec s)
  exact DFunLike.congr_fun (mfderiv_comp s hq hs).symm v

theorem constant_sectionForm (g : G.MatrixCarrier) (s : S.carrier) :
    sectionForm (G.productBundle S) (G.productConnection S) s
      (G.productFrame S (fun _ => g) contMDiff_const s) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (G.product_sectionForm S (fun _ => g) contMDiff_const s v).trans
    (DFunLike.congr_fun (hasMFDerivAt_const («I» := R) (I' := T) g s).mfderiv v)

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
