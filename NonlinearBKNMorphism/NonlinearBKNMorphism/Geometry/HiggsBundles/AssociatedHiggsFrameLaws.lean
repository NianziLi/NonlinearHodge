import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsWirtingerCalculus

noncomputable section
open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
namespace NzLean.NonlinearHarmonicMetrics.Lemma54
universe u

section FiberFormula

variable (S Y : ComplexManifold.{u})
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

def fiber02 (Γ : FiberCoefficients S Y) (u v : S.model) : Y.model :=
  delta false (fun x => Γ v x 0) 0 u - delta false (fun x => Γ u x 0) 0 v +
    fieldBracket (Γ u 0) (Γ v 0) 0

/-- Equation pseudo_curv11_loc, with the holomorphic argument first. -/
def fiber11 (Γ Φ : FiberCoefficients S Y) (u v : S.model) : Y.model :=
  -(delta false (fun x => Φ u x 0) 0 v) +
    fderiv ℂ (Γ v 0) 0 (Φ u 0 0) - fderiv ℂ (Φ u 0) 0 (Γ v 0 0)

omit [IsScalarTower ℝ ℂ S.model] [IsScalarTower ℝ ℂ Y.model] in
lemma fiber11_bracket (Γ Φ : FiberCoefficients S Y) (u v : S.model) :
    fiber11 S Y Γ Φ u v =
      -(delta false (fun x => Φ u x 0) 0 v + fieldBracket (Γ v 0) (Φ u 0) 0) := by
  unfold fiber11 fieldBracket
  abel

def fiberValue (Γ Φ : FiberCoefficients S Y) (u v : S.model) : Y.model :=
  fiber02 S Y Γ u v + (fiber11 S Y Γ Φ u v - fiber11 S Y Γ Φ v u) +
    fieldBracket (Φ u 0) (Φ v 0) 0

end FiberFormula

def inducedFamily (S G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (y : Y.carrier)
    (B : S.model → S.model → G.model) : FiberCoefficients S Y :=
  fun u x z => tau (actionAt G Y y) z (B u x)

/-- The three independent calculations of Lemma 5.4. The first uses
the derivative and bracket identities of Lemma 2.32. The second uses
the signed infinitesimal action on two Higgs coefficients. The third
uses the local mixed pseudo-curvature formula in each exterior order. -/
lemma local_comparison (S G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    (hG : HolomorphicProduct G) (hY : HolomorphicActionOps G Y) (y : Y.carrier)
    (B T : S.model → S.model → G.model)
    (dB : ∀ u, DifferentiableAt ℝ (B u) 0)
    (dT : ∀ u, DifferentiableAt ℝ (T u) 0) (u v : S.model) :
    fiberValue S Y (inducedFamily S G Y y B) (inducedFamily S G Y y T) u v =
      tau (actionAt G Y y) 0 (principalValue S G B T u v) := by
  have hd (f : S.model → G.model) (hf : DifferentiableAt ℝ f 0) (w : S.model) :
      delta false (fun x => tau (actionAt G Y y) 0 (f x)) 0 w =
        tau (actionAt G Y y) 0 (delta false f 0 w) :=
    delta_map _ hf false w
  have h02 : fiber02 S Y (inducedFamily S G Y y B) u v =
      tau (actionAt G Y y) 0 (principal02 S G B u v) := by
    unfold fiber02 principal02 inducedFamily
    rw [hd (B v) (dB v) u, hd (B u) (dB u) v,
      bracket_image G Y hG hY y (B u 0) (B v 0)]
    simp only [map_add, map_sub]
  have h20 : fieldBracket (inducedFamily S G Y y T u 0)
      (inducedFamily S G Y y T v 0) 0 =
      tau (actionAt G Y y) 0 (algebraBracket (unitProduct G) (T u 0) (T v 0)) :=
    bracket_image G Y hG hY y (T u 0) (T v 0)
  have h11 (r t : S.model) :
      fiber11 S Y (inducedFamily S G Y y B) (inducedFamily S G Y y T) r t =
        tau (actionAt G Y y) 0 (principal11 S G B T r t) := by
    rw [fiber11_bracket]
    unfold principal11 inducedFamily
    rw [hd (T r) (dT r) t, bracket_image G Y hG hY y (B t 0) (T r 0)]
    simp only [map_neg, map_add]
  unfold fiberValue principalValue
  rw [h02, h11 u v, h11 v u, h20, half_exterior G (T u 0) (T v 0)]
  simp only [map_add, map_sub]

/-- Differentiability of the infinitesimal action jointly in the Lie
algebra argument and the fiber coordinate. -/
lemma tau_joint {L : Type u} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (m : L × L → L)
    (hm : ∀ᶠ p in 𝓝 ((0 : L),(0 : L)), ContDiffAt ℂ 2 m p) (a : L) :
    DifferentiableAt ℂ (fun p : L × L => tau m p.2 p.1) (a,0) := by
  have hc : ContDiffAt ℂ 2 m (0,0) := hm.self_of_nhds
  have hs : ContDiffAt ℂ 1 (fderiv ℂ m) (0,0) := hc.fderiv_right (by decide)
  have hzero : DifferentiableAt ℂ (fun _ : L × L => (0 : L)) (a,0) :=
    differentiableAt_const (0 : L)
  have hi : DifferentiableAt ℂ (fun p : L × L => ((0 : L),p.2)) (a,0) :=
    hzero.prodMk (ContinuousLinearMap.snd ℂ L L).differentiableAt
  have hv : DifferentiableAt ℂ (fun p : L × L => (-p.1,(0 : L))) (a,0) :=
    (ContinuousLinearMap.fst ℂ L L).differentiableAt.neg.prodMk hzero
  have hd : DifferentiableAt ℂ
      (fun p : L × L => fderiv ℂ m (0,p.2) (-p.1,0)) (a,0) :=
    ((hs.differentiableAt (by decide)).comp (a,0) hi).clm_apply hv
  refine (hd.hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [hi.continuousAt.tendsto.eventually hm] with p hp
  have dp : DifferentiableAt ℂ m (0,p.2) := hp.differentiableAt (by decide)
  have dc : HasFDerivAt (fun _ : L => p.2) (0 : L →L[ℂ] L) 0 := by
    apply hasFDerivAt_const
  have inc : HasFDerivAt (fun w : L => (w,p.2))
      ((ContinuousLinearMap.id ℂ L).prod (0 : L →L[ℂ] L)) 0 :=
    (ContinuousLinearMap.id ℂ L).hasFDerivAt.prodMk dc
  change tau m p.2 p.1 = fderiv ℂ m (0,p.2) (-p.1,0)
  rw [← negative_slice m p.2 p.1 dp]
  exact DFunLike.congr_fun (dp.hasFDerivAt.comp 0 inc).fderiv (-p.1)

/-- In principal product coordinates the right-invariant vertical
field is the signed fundamental field for left multiplication on G.
Its value at the identity is the negative of its coefficient. -/
def regularLift (S G : ComplexManifold.{u}) [Group G.carrier]
    (f : S.model → G.model) (p : S.model × G.model) : G.model :=
  tau (actionAt G G (1 : G.carrier)) p.2 (f p.1)

/-- Differentiating the associated orbit map sends the principal lift
to precisely the induced family used in the local comparison. -/
lemma regular_projects (S G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (y : Y.carrier)
    (B : S.model → S.model → G.model) (u x : S.model) :
    ∀ᶠ z in 𝓝 (0 : Y.model),
      fderiv ℂ (fun a => actionAt G Y y (a,z)) 0
        (regularLift S G (B u) (x,0)) = inducedFamily S G Y y B u x z := by
  have c : ContinuousAt (fun z : Y.model => ((0 : G.model),z)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.tendsto.eventually (action_near G Y hY y)] with z hz
  change fderiv ℂ (fun a => actionAt G Y y (a,z)) 0
    (tau (actionAt G G (1 : G.carrier)) 0 (B u x)) = tau (actionAt G Y y) z (B u x)
  rw [tau_one G hG]
  exact negative_slice (actionAt G Y y) z (B u x) (hz.differentiableAt (by decide))

section RegularAction

variable (S G : ComplexManifold.{u}) [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]

omit [IsScalarTower ℝ ℂ S.model] in
lemma regular_differentiable (hG : HolomorphicProduct G)
    (f : S.model → G.model) (df : DifferentiableAt ℝ f 0) :
    DifferentiableAt ℝ (regularLift S G f) 0 ∧
      DifferentiableAt ℂ (fun z : G.model => regularLift S G f (0,z)) 0 := by
  let F : G.model × G.model → G.model :=
    fun p => tau (actionAt G G (1 : G.carrier)) p.2 p.1
  let m : S.model × G.model → G.model × G.model := fun p => (f p.1,p.2)
  let j : G.model → G.model × G.model := fun z => (f 0,z)
  have d : DifferentiableAt ℂ F (f 0,0) :=
    tau_joint (actionAt G G (1 : G.carrier))
      (action_near G G hG (1 : G.carrier)) (f 0)
  have dm : DifferentiableAt ℝ m 0 :=
    (df.comp (0 : S.model × G.model)
      (ContinuousLinearMap.fst ℝ S.model G.model).differentiableAt).prodMk
      (ContinuousLinearMap.snd ℝ S.model G.model).differentiableAt
  have dc : DifferentiableAt ℂ (fun _ : G.model => f 0) 0 :=
    differentiableAt_const (f 0)
  have dj : DifferentiableAt ℂ j 0 :=
    dc.prodMk (ContinuousLinearMap.id ℂ G.model).differentiableAt
  have dr : DifferentiableAt ℝ F (m 0) :=
    (d.hasFDerivAt.restrictScalars ℝ).differentiableAt
  have dz : DifferentiableAt ℂ F (j 0) := d
  have hr : DifferentiableAt ℝ (F ∘ m) 0 := dr.comp 0 dm
  have hz : DifferentiableAt ℂ (F ∘ j) 0 := dz.comp 0 dj
  exact ⟨hr,hz⟩

lemma regular_bracket (hG : HolomorphicProduct G)
    (f g : S.model → G.model) (df : DifferentiableAt ℝ f 0)
    (dg : DifferentiableAt ℝ g 0) (u v : S.model) :
    liftBracket u v (regularLift S G f) (regularLift S G g) =
      -principalPair S G u v f g := by
  obtain ⟨df',vf⟩ := regular_differentiable S G hG f df
  obtain ⟨dg',vg⟩ := regular_differentiable S G hG g dg
  have hd (q : S.model → G.model) (dq : DifferentiableAt ℝ q 0) (w : S.model) :
      delta false (fun x => tau (actionAt G G (1 : G.carrier)) 0 (q x)) 0 w =
        tau (actionAt G G (1 : G.carrier)) 0 (delta false q 0 w) :=
    delta_map _ dq false w
  refine (liftBracket_formula df' dg' vf vg u v).trans ?_
  refine Eq.trans ?_ (tau_one G hG (principalPair S G u v f g))
  change delta false (fun x => tau (actionAt G G (1 : G.carrier)) 0 (g x)) 0 u -
    delta false (fun x => tau (actionAt G G (1 : G.carrier)) 0 (f x)) 0 v +
    fieldBracket (fun z => tau (actionAt G G (1 : G.carrier)) z (f 0))
      (fun z => tau (actionAt G G (1 : G.carrier)) z (g 0)) 0 = _
  rw [hd g dg u, hd f df v, bracket_image G G hG hG (1 : G.carrier) (f 0) (g 0)]
  simp only [principalPair, map_add, map_sub]

lemma principalPair_change (hG : HolomorphicProduct G)
    (K : S.model × G.model → G.model) (J : G.model →L[ℂ] G.model)
    (k0 : K 0 = 0) (dk : ContDiffAt ℝ 2 K 0)
    (dj : ∀ a : G.model, fderiv ℝ K 0 (0,a) = J a) (u v : S.model)
    {f g f' g' : S.model → G.model}
    (df : DifferentiableAt ℝ f 0) (dg : DifferentiableAt ℝ g 0)
    (df' : DifferentiableAt ℝ f' 0) (dg' : DifferentiableAt ℝ g' 0)
    (cf : Carries K u (regularLift S G f) (regularLift S G f'))
    (cg : Carries K v (regularLift S G g) (regularLift S G g')) :
    principalPair S G u v f' g' = J (principalPair S G u v f g) := by
  obtain ⟨d₁,_⟩ := regular_differentiable S G hG f df
  obtain ⟨d₂,_⟩ := regular_differentiable S G hG g dg
  obtain ⟨d₃,v₃⟩ := regular_differentiable S G hG f' df'
  obtain ⟨d₄,v₄⟩ := regular_differentiable S G hG g' dg'
  have e := liftBracket_change k0 dk dj cf cg d₁ d₂ d₃ d₄ v₃ v₄
  rw [regular_bracket S G hG f' g' df' dg' u v,
    regular_bracket S G hG f g df dg u v, map_neg] at e
  simpa only [neg_neg] using congrArg (fun z : G.model => -z) e

end RegularAction

/-- A fixed vector in the centered base chart, expressed in the
tangent coordinates at its varying image. -/
def baseVector (S : ComplexManifold.{u}) (s : S.carrier) (x u : S.model) :
    S.model :=
  mfderiv 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) (fromCenter S s) x u

def form01 (S G : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [NormedSpace ℝ G.model]
    (B : S.carrier → S.carrier → S.model →L[ℝ] G.model)
    (i s : S.carrier) (u x : S.model) : G.model :=
  B i (fromCenter S s x) (baseVector S s x u)

def form10 (S G : ComplexManifold.{u})
    (T : S.carrier → S.carrier → S.model →L[ℂ] G.model)
    (i s : S.carrier) (u x : S.model) : G.model :=
  T i (fromCenter S s x) (baseVector S s x u)

section Bundle

variable {S G : ComplexManifold.{u}} {P E : Type u} [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  (D : Principal S G P E)

/-- The principal product frames are smooth. No holomorphic
trivialization of the principal bundle is required. -/
abbrev PrincipalCover := (i : S.carrier) → Frame D i

def chooseCover : PrincipalCover D := fun i => Classical.choice (D.charts i)

lemma frame_recover (C : PrincipalCover D) (i s : S.carrier)
    (hi : s ∈ (C i).dom) (p : P) (hp : D.proj p = s) :
    D.right ((C i).sec s) ((C i).coord p) = p := by
  subst s
  exact (C i).recover p hi

lemma coord_right (C : PrincipalCover D) (i : S.carrier) (p : P)
    (hp : D.proj p ∈ (C i).dom) (g : G.carrier) :
    (C i).coord (D.right p g) = (C i).coord p * g := by
  calc
    _ = (C i).coord (D.right
        (D.right ((C i).sec (D.proj p)) ((C i).coord p)) g) := by
      rw [(C i).recover p hp]
    _ = _ := by
      rw [D.right_mul, (C i).coord_sec (D.proj p) hp]

def transition (C : PrincipalCover D) (i j s : S.carrier) : G.carrier :=
  (C i).coord ((C j).sec s)

lemma transition_spec (C : PrincipalCover D) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) :
    D.right ((C i).sec s) (transition D C i j s) = (C j).sec s :=
  frame_recover D C i s hi _ ((C j).over s hj)

/-- Change principal chart from j to i, followed by a fixed right
translation. Right translation preserves the invariant lifts. -/
def productChange (C : PrincipalCover D) (i j : S.carrier) (a : G.carrier)
    (p : S.carrier × G.carrier) : G.carrier :=
  (C i).coord (D.right (D.right ((C j).sec p.1) p.2) a)

lemma productChange_at (C : PrincipalCover D) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) (a g : G.carrier) :
    productChange D C i j a (s,g) = transition D C i j s * g * a := by
  have hm : D.proj ((C j).sec s) ∈ (C i).dom := by
    rw [(C j).over s hj]
    exact hi
  have hm' : D.proj (D.right ((C j).sec s) g) ∈ (C i).dom := by
    rw [D.over]
    exact hm
  change (C i).coord (D.right (D.right ((C j).sec s) g) a) =
    (C i).coord ((C j).sec s) * g * a
  rw [coord_right D C i _ hm' a, coord_right D C i _ hm g]

/-- Fixed translation by t(s)⁻¹ centers both group coordinates at one.
The vertical differential of this map is Ad(t(s)). -/
def frameChange (C : PrincipalCover D) (i j s : S.carrier)
    (w : S.model × G.model) : G.model :=
  centered G 1 (productChange D C i j (transition D C i j s)⁻¹
    (fromCenter S s w.1, fromCenter G 1 w.2))

lemma frameChange_fiber (C : PrincipalCover D) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) :
    (fun z : G.model => frameChange D C i j s (0,z)) =
      conjugationAt G (transition D C i j s) := by
  funext z
  change centered G 1 (productChange D C i j (transition D C i j s)⁻¹
      (fromCenter S s 0, fromCenter G 1 z)) =
    centered G 1 (transition D C i j s * fromCenter G 1 z *
      (transition D C i j s)⁻¹)
  rw [fromCenter_zero, productChange_at D C i j s hi hj]

lemma frameChange_zero (C : PrincipalCover D) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) :
    frameChange D C i j s 0 = 0 := by
  have e := congrFun (frameChange_fiber D C i j s hi hj) 0
  change frameChange D C i j s 0 = conjugationAt G (transition D C i j s) 0 at e
  simpa only [conjugationAt, fromCenter_zero, mul_one, mul_inv_cancel,
    centered_self] using e

/-- Smoothness follows from the given principal charts and right
action independently of the Dolbeault operator and Higgs field. -/
lemma frameChange_smooth (C : PrincipalCover D) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) :
    ContDiffAt ℝ 2 (frameChange D C i j s) 0 := by
  let _ := D.smoothTotal
  let I := ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,G.model)
  let o : S.carrier × G.carrier := (s,1)
  let a := (transition D C i j s)⁻¹
  let p : S.carrier × G.carrier → P := fun w => D.right ((C j).sec w.1) w.2
  let r : S.carrier × G.carrier → P := fun w => D.right (p w) a
  let F := productChange D C i j a
  have ds : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,E) ∞ (C j).sec s :=
    ((C j).smooth_sec s hj).contMDiffAt ((C j).open_dom.mem_nhds hj)
  have d₁ : ContMDiffAt I 𝓘(ℝ,S.model) ∞
      (fun w : S.carrier × G.carrier => w.1) o := contMDiff_fst.contMDiffAt
  have d₂ : ContMDiffAt I 𝓘(ℝ,G.model) ∞
      (fun w : S.carrier × G.carrier => w.2) o := contMDiff_snd.contMDiffAt
  have dp : ContMDiffAt I 𝓘(ℝ,E) ∞ p o :=
    D.smoothRight.contMDiffAt.comp o ((ds.comp o d₁).prodMk d₂)
  have da : ContMDiffAt I 𝓘(ℝ,G.model) ∞
      (fun _ : S.carrier × G.carrier => a) o := contMDiffAt_const
  have dr : ContMDiffAt I 𝓘(ℝ,E) ∞ r o :=
    D.smoothRight.contMDiffAt.comp o (dp.prodMk da)
  have hr : r o ∈ D.proj ⁻¹' (C i).dom := by
    change D.proj (D.right (D.right ((C j).sec s) 1) a) ∈ (C i).dom
    rw [D.over, D.over, (C j).over s hj]
    exact hi
  have dc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ (C i).coord (r o) :=
    ((C i).smooth_coord (r o) hr).contMDiffAt
      (((C i).open_dom.preimage D.smoothProj.continuous).mem_nhds hr)
  have dF : ContMDiffAt I 𝓘(ℝ,G.model) ∞ F o := dc.comp o dr
  have h := (contMDiffAt_iff.mp dF).2
  have ran : Set.range I = Set.univ := by
    ext z
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨z,rfl⟩
  have hd := h.contDiffAt (by rw [ran]; exact Filter.univ_mem)
  let c : S.model × G.model :=
    (chartAt S.model s s, chartAt G.model (1 : G.carrier) 1)
  let back : S.model × G.model → S.carrier × G.carrier := fun w =>
    ((chartAt S.model s).symm w.1, (chartAt G.model (1 : G.carrier)).symm w.2)
  change ContDiffAt ℝ ∞ (fun w => chartAt G.model (F o) (F (back w))) c at hd
  have fo : F o = (1 : G.carrier) := by
    change productChange D C i j a (s,1) = 1
    rw [productChange_at D C i j s hi hj, mul_one]
    exact mul_inv_cancel _
  rw [fo] at hd
  let V : S.model × G.model → G.model :=
    fun w => chartAt G.model (1 : G.carrier) (F (back w))
  have dv : ContDiffAt ℝ ∞ V ((0 : S.model × G.model) + c) := by
    rw [zero_add]
    exact hd
  have shift : ContDiffAt ℝ ∞ (fun w : S.model × G.model => w + c) 0 :=
    contDiffAt_id.add contDiffAt_const
  have cn : ContDiffAt ℝ ∞ (fun _ : S.model × G.model =>
      chartAt G.model (1 : G.carrier) 1) 0 := contDiffAt_const
  have shifted : ContDiffAt ℝ ∞
      (V ∘ (fun w : S.model × G.model => w + c)) 0 := by
    refine ContDiffAt.comp (0 : S.model × G.model) ?_ shift
    exact dv
  have hsub := shifted.sub cn
  have expression : frameChange D C i j s =
      (fun w : S.model × G.model =>
        (V ∘ (fun z : S.model × G.model => z + c)) w -
          chartAt G.model (1 : G.carrier) 1) := by
    funext w
    rfl
  have full : ContDiffAt ℝ ∞ (frameChange D C i j s) 0 := by
    rw [expression]
    exact hsub
  apply full.of_le
  simp

lemma frameChange_vertical (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) :
    DifferentiableAt ℂ (fun z : G.model => frameChange D C i j s (0,z)) 0 := by
  rw [frameChange_fiber D C i j s hi hj]
  exact conjugation_diff G hG _

lemma frameChange_adjoint (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom)
    (a : G.model) :
    fderiv ℝ (frameChange D C i j s) 0 (0,a) =
      adjointD G (transition D C i j s) a := by
  have d := (frameChange_smooth D C i j s hi hj).differentiableAt (by decide)
  rw [vertical_derivative d (frameChange_vertical D hG C i j s hi hj) a,
    frameChange_fiber D C i j s hi hj]
  rfl

end Bundle
end NzLean.NonlinearHarmonicMetrics.Lemma54
end
