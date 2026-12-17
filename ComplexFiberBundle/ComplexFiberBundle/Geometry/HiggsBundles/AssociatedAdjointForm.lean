import ComplexFiberBundle.Geometry.HiggsBundles.PseudocurvatureCorrespondence
import ComplexFiberBundle.Geometry.HiggsBundles.CompactFieldBasis

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

open ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition56

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IP" => 𝓘(ℝ,P.model)
local notation "IH" => 𝓘(ℝ,H.model)
local notation "JS" => 𝓘(ℂ,S.model)
local notation "JH" => 𝓘(ℂ,H.model)
local instance localRealBridge58 (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)

open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NonlinearHodge.PaperGeometry.AssociatedHiggs

private theorem asReal {A B : ComplexManifold.{0}} {f : A.carrier → B.carrier} {x : A.carrier}
    (h : ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,A.model) 𝓘(ℝ,B.model) ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

private theorem prodSmooth (C : CompactLieInclusion H.model K H.carrier J) :
    ContMDiff (ModelWithCorners.prod JH JH) JH ∞ (fun z : H.carrier × H.carrier => z.1 * z.2) := by
  have reg : IsManifold (ModelWithCorners.prod JH JH) ⊤ (H.carrier × H.carrier) := inferInstance
  let : ChartedSpace (H.model × H.model) (H.carrier × H.carrier) :=
    prodChartedSpace H.model H.carrier H.model H.carrier
  let M : ComplexManifold.{0} :=
    { carrier := H.carrier × H.carrier
      model := H.model × H.model
      charted := prodChartedSpace H.model H.carrier H.model H.carrier
      smoothAtlas := by rw [modelWithCornersSelf_prod]; exact reg }
  let F : ComplexManifold.HolomorphicMap M H :=
    ⟨fun z : H.carrier × H.carrier => z.1 * z.2, by
      change MDifferentiable 𝓘(ℂ,H.model × H.model) JH (fun z : H.carrier × H.carrier => z.1 * z.2)
      rw [modelWithCornersSelf_prod]
      exact C.complexMul⟩
  rw [← modelWithCornersSelf_prod]
  exact F.contMDiff_infty

private theorem prodReal (C : CompactLieInclusion H.model K H.carrier J) :
    ContMDiff (ModelWithCorners.prod IH IH) IH ∞ (fun z : H.carrier × H.carrier => z.1 * z.2) := by
  intro x
  have h := prodSmooth C x
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

private theorem invReal (C : CompactLieInclusion H.model K H.carrier J) :
    ContMDiff IH IH ∞ (fun g : H.carrier => g⁻¹) := by
  let F : ComplexManifold.HolomorphicMap H H := ⟨_,C.complexInv⟩
  exact fun x => asReal (F.contMDiff_infty x)

/-- A system of smooth sections adapted to the reduction. -/
def Cover.sec (U : Cover Q i) (a s : S.carrier) : P.carrier := i.inc ((U.F a).σ s)

theorem Cover.sec_smooth (U : Cover Q i) (a : S.carrier) :
    ContMDiffOn IS IP ∞ (U.sec a) (U.patch a) := i.smooth.comp_contMDiffOn (U.F a).smooth

theorem Cover.sec_over (U : Cover Q i) {a s : S.carrier} (hs : s ∈ U.patch a) :
    π.proj (U.sec a s) = s := (i.over _).trans ((U.F a).section_eq s hs)

def Cover.coord (U : Cover Q i) (a : S.carrier) (p : P.carrier) : H.carrier := by
  classical
  exact if hp : π.proj p ∈ U.patch a then
    (π.torsor (U.sec a (π.proj p)) p (U.sec_over hp)).choose else 1

theorem Cover.recover (U : Cover Q i) {a : S.carrier} {p : P.carrier} (hp : π.proj p ∈ U.patch a) :
    π.act (U.sec a (π.proj p),U.coord a p) = p := by
  rw [Cover.coord,dite_eq_left hp]
  exact (π.torsor _ _ (U.sec_over hp)).choose_spec.1

theorem Cover.sec_coord (U : Cover Q i) {a s : S.carrier} (hs : s ∈ U.patch a) (g : H.carrier) :
    U.coord a (π.act (U.sec a s,g)) = g := by
  have he : π.proj (π.act (U.sec a s,g)) = s := (π.over _ _).trans (U.sec_over hs)
  have hr := U.recover (p:=π.act (U.sec a s,g)) (a:=a) (by rw [he];exact hs)
  rw [he] at hr
  exact (π.torsor _ _ ((U.sec_over hs).trans he.symm)).unique hr rfl

theorem Cover.coord_smooth (U : Cover Q i) (a : S.carrier) :
    ContMDiffOn IP IH ∞ (U.coord a) (π.proj ⁻¹' U.patch a) := by
  intro p hp
  change π.proj p ∈ U.patch a at hp
  obtain ⟨O,σ,τ,ho,hso,_,ht⟩ := π.frames (π.proj p)
  have d := asReal (π.regularProj p)
  have hs := (U.sec_smooth a).contMDiffAt ((U.F a).open_base.mem_nhds hp)
  have du : ContMDiffAt IP IH ∞ (τ ∘ U.sec a ∘ π.proj) p :=
    (asReal (ht (U.sec a (π.proj p)) (by rw [U.sec_over hp]; exact hso)).2).comp p (hs.comp p d)
  have dv : ContMDiffAt IP IH ∞ τ p := asReal (ht p hso).2
  apply ContMDiffAt.contMDiffWithinAt
  apply ((prodReal C _).comp p (((invReal C _).comp p du).prodMk dv)).congr_of_eventuallyEq
  filter_upwards [d.continuousAt.eventually (ho.eventually_mem hso),
    d.continuousAt.eventually ((U.F a).open_base.eventually_mem hp)] with q hq hq'
  have H₁ := (ht (U.sec a (π.proj q)) (by rw [U.sec_over (a:=a) hq']; exact hq)).1
  rw [U.sec_over (a:=a) hq'] at H₁
  apply (π.torsor (U.sec a (π.proj q)) q (U.sec_over (a:=a) hq')).unique (U.recover hq')
  change π.act (U.sec a (π.proj q),(τ (U.sec a (π.proj q)))⁻¹ * τ q) = q
  calc
    _ = π.act (π.act (σ (π.proj q),τ (U.sec a (π.proj q))), (τ (U.sec a (π.proj q)))⁻¹ * τ q) := by rw [H₁]
    _ = q := by rw [π.rightMul,mul_inv_cancel_left]; exact (ht q hq).1

def Cover.productChart (U : Cover Q i) (a : S.carrier) :
    ProductChart S H P.carrier P.model π.proj (fun p g => π.act (p,g)) a :=
  ⟨U.patch a,(U.F a).open_base,U.covers a,U.sec a,U.coord a,U.sec_smooth a,U.coord_smooth a,
    fun _ h => U.sec_over h,fun _ h => U.sec_coord h,fun _ h => U.recover h⟩

def Cover.principal (U : Cover Q i) : Principal S H P.carrier P.model where
  smoothTotal := inferInstance
  holMul := C.complexMul
  holInv := C.complexInv
  proj := π.proj
  right p g := π.act (p,g)
  smoothProj p := asReal (π.regularProj p)
  smoothRight p := by
    have h := π.regularAct p
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  right_one := π.rightOne
  right_mul := π.rightMul
  over := π.over
  charts a := ⟨U.productChart a⟩

def Cover.principalCover (U : Cover Q i) : PrincipalCover U.principal :=
  U.productChart

theorem Cover.transition_eq (U : Cover Q i) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) :
    NzLean.NonlinearHarmonicMetrics.Lemma54.transition
      U.principal U.principalCover a b s = C.hom (U.change a b s) := by
  change U.coord a (U.sec b s) = _
  have h : π.act (U.sec a s,C.hom (U.change a b s)) = U.sec b s :=
    (i.intertwines _ _).symm.trans (congrArg i.inc (U.change_eq ha hb))
  rw [← h,U.sec_coord ha]

private theorem centeredSmooth (A : ComplexManifold.{0}) (x y : A.carrier)
    (h : y ∈ (chartAt A.model x).source) :
    ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,A.model) ∞ (encode A x) y := by
  have d : ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,A.model) ∞ (chartAt A.model x) y :=
    contMDiffOn_chart.contMDiffAt ((chartAt A.model x).open_source.mem_nhds h)
  have b : ContDiffAt ℂ ∞ (fun z : A.model => z - chartAt A.model x x) (chartAt A.model x y) :=
    contDiffAt_id.sub contDiffAt_const
  exact b.contMDiffAt.comp y d

private theorem decodeSmooth (A : ComplexManifold.{0}) (x : A.carrier) {z : A.model}
    (h : z ∈ centeredTarget A x) :
    ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,A.model) ∞ (decode A x) z := by
  have d : ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,A.model) ∞ (chartAt A.model x).symm
      (z + chartAt A.model x x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt A.model x).open_target.mem_nhds h)
  have b : ContDiffAt ℂ ∞ (fun w : A.model => w + chartAt A.model x x) z :=
    contDiffAt_id.add contDiffAt_const
  exact d.comp z b.contMDiffAt

private theorem productHol (C : CompactLieInclusion H.model K H.carrier J) :
    HolomorphicProduct H := by
  refine ⟨C.complexMul.continuous,?_⟩
  intro a b
  let f := fun z : H.model × H.model => decode H a z.1 * decode H b z.2
  have d (z : H.model × H.model) (ha : z.1 ∈ centeredTarget H a) (hb : z.2 ∈ centeredTarget H b) :
      ContMDiffAt 𝓘(ℂ,H.model × H.model) JH ∞ f z := by
    have fst : ContMDiffAt 𝓘(ℂ,H.model × H.model) JH ∞ Prod.fst z :=
      contDiffAt_fst.contMDiffAt
    have snd : ContMDiffAt 𝓘(ℂ,H.model × H.model) JH ∞ Prod.snd z :=
      contDiffAt_snd.contMDiffAt
    exact (prodSmooth C _).comp z (((decodeSmooth H a ha).comp z fst).prodMk
      ((decodeSmooth H b hb).comp z snd))
  have d0 := (d (0,0) (zero_mem_centeredTarget H a) (zero_mem_centeredTarget H b)).continuousAt
  have hsrc : f (0,0) ∈ (chartAt H.model (a*b)).source := by simp [f,mem_chart_source]
  filter_upwards [prod_mem_nhds
    ((centeredTarget_open H a).mem_nhds (zero_mem_centeredTarget H a))
    ((centeredTarget_open H b).mem_nhds (zero_mem_centeredTarget H b)),
    d0.eventually ((chartAt H.model (a*b)).open_source.eventually_mem hsrc)] with z hz hs
  exact ((centeredSmooth H _ _ hs).comp z (d z hz.1 hz.2)).contDiffAt.of_le (by simp)

private theorem adG_eq (C : CompactLieInclusion H.model K H.carrier J) (k : J) :
    adjointD H (C.hom k) = adG C k := by
  let g := C.hom k
  let f := fun u : H.carrier => g * u * g⁻¹
  have df : MDifferentiableAt JH JH f (1 : H.carrier) :=
    (C.complexMul _).comp 1 (((C.complexMul _).comp 1
      ((mdifferentiableAt_const (c:=g)).prodMk mdifferentiableAt_id)).prodMk
        (mdifferentiableAt_const (c:=g⁻¹)))
  have enc (z : H.carrier) (hz : z = 1) : HasMFDerivAt JH JH (encode H 1) z
      (ContinuousLinearMap.id ℂ H.model) := by
    subst z
    exact encode_derivative_center H 1
  have de := enc _ (show f (decode H 1 0) = 1 by simp [f])
  have dh : HasMFDerivAt JH JH f (decode H 1 0) (adG C k) := by
    rw [decode_zero]
    exact df.hasMFDerivAt
  have h := (de.comp 0 (dh.comp 0 (decode_derivative_zero H 1))).mfderiv
  rw [mfderiv_eq_fderiv] at h
  exact h

omit [Group H.carrier] in
private theorem form10_zero
    (T : S.carrier → S.carrier → S.model →L[ℂ] H.model) (a s : S.carrier) (u : S.model) :
    form10 S H T a s u 0 = T a s u := by
  have h : NzLean.NonlinearHarmonicMetrics.Lemma54.baseVector S s 0 u = u := by
    exact DFunLike.congr_fun (decode_derivative_zero S s).mfderiv u
  rw [form10,h,fromCenter_zero]

theorem Cover.adjoint_change (U : Cover Q i)
    (θ : AdjointHiggsField U.principal U.principalCover)
    (a b s : S.carrier) (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) (v : S.model) :
    θ.T a s v = adG C (U.change a b s) (θ.T b s v) := by
  have h := higgs_change U.principal (productHol C) U.principalCover θ a b s ha hb v
  rw [form10_zero,form10_zero,U.transition_eq ha hb,adG_eq] at h
  exact h

omit [Group H.carrier] in
private theorem varyVector (f : S.model → S.model →L[ℂ] H.model)
    (hf : ∀ v, ContDiffAt ℝ ∞ (fun x => f x v) 0)
    {v : S.model → S.model} (hv : ContDiffAt ℝ ∞ v 0) :
    ContDiffAt ℝ ∞ (fun x => f x (v x)) 0 := by
  let b := Module.finBasis ℝ S.model
  have e : (fun x => f x (v x)) = fun x => ∑ j, (b.repr (v x)) j • f x (b j) := by
    funext x
    have h := congrArg ((f x).restrictScalars ℝ) (b.sum_repr (v x))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [e]
  apply ContDiffAt.sum
  intro j _
  have hl : ContDiffAt ℝ ∞ ((b.coord j).toContinuousLinearMap ∘ v) 0 :=
    (b.coord j).toContinuousLinearMap.contDiff.contDiffAt.comp _ hv
  exact hl.smul (hf (b j))


private def chartVector (S : ComplexManifold.{0}) (p s : S.carrier) (u z : S.model) :
    S.model :=
  let e := chartAt S.model p
  fderiv ℂ (encode S s ∘ e.symm) (e (decode S s z)) u

private theorem chartVectorSmooth (p s : S.carrier) (hs : s ∈ (chartAt S.model p).source)
    (u : S.model) : ContDiffAt ℝ ∞ (chartVector S p s u) 0 := by
  let e := chartAt S.model p
  have de : ContMDiffAt JS JS ∞ e s := contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)
  have di : ContMDiffAt JS JS ∞ e.symm (e s) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
  have h : ContDiffAt ℂ ∞ (encode S s ∘ e.symm) (e s) := by
    have hq : e.symm (e s) ∈ (chartAt S.model s).source := by
      rw [e.left_inv hs]; exact mem_chart_source _ _
    exact ((centeredSmooth S s _ hq).comp _ di).contDiffAt
  have d : ContDiffAt ℂ ∞ (e ∘ decode S s) 0 := by
    have d' : ContMDiffAt JS JS ∞ e (decode S s 0) := by rw [decode_zero]; exact de
    exact (d'.comp 0 (decodeSmooth S s (zero_mem_centeredTarget S s))).contDiffAt
  have h' : ContDiffAt ℂ ∞ (fderiv ℂ (encode S s ∘ e.symm)) ((e ∘ decode S s) 0) := by
    rw [Function.comp_apply,decode_zero]
    exact h.fderiv_right (by simp)
  exact ((h'.comp 0 d).clm_apply (contDiffAt_const (c:=u))).restrict_scalars ℝ

private theorem chartVector_eq (p s t : S.carrier)
    (hs : t ∈ (chartAt S.model s).source) (hp : t ∈ (chartAt S.model p).source)
    (u : S.model) :
    NzLean.NonlinearHarmonicMetrics.Lemma54.baseVector S s (encode S s t)
      (chartVector S p s u (encode S s t)) =
    NzLean.NonlinearHarmonicMetrics.Definition55.baseVector S p t u := by
  let e := chartAt S.model p
  let g := encode S s ∘ e.symm
  have h : e.symm (e t) ∈ (chartAt S.model s).source := by rw [e.left_inv hp]; exact hs
  have di : MDifferentiableAt JS JS e.symm (e t) :=
    (mdifferentiable_chart p).mdifferentiableAt_symm (e.map_source hp)
  have dg : MDifferentiableAt JS JS g (e t) := (encode_hol S h).comp _ di
  have he : g (e t) = encode S s t := by simp only [g,Function.comp_apply,e.left_inv hp]
  have ht : g (e t) ∈ centeredTarget S s := by
    rw [he]
    change (chartAt S.model s t - chartAt S.model s s) + chartAt S.model s s ∈
      (chartAt S.model s).target
    rw [sub_add_cancel]
    exact (chartAt S.model s).map_source hs
  have ha : decode S s ∘ g =ᶠ[𝓝 (e t)] ⇑e.symm := by
    filter_upwards [di.continuousAt.eventually ((chartAt S.model s).open_source.eventually_mem h)]
      with y hy
    exact decode_encode S hy
  have hm := ha.mfderiv_eq (I:=JS) (I':=JS)
  rw [mfderiv_comp _ (decode_hol S ht) dg,mfderiv_eq_fderiv] at hm
  have hv : (mfderiv JS JS (decode S s) (g (e t)) (fderiv ℂ g (e t) u) : S.model) =
      mfderiv JS JS e.symm (e t) u := DFunLike.congr_fun hm u
  rw [he] at hv
  unfold chartVector
  rw [decode_encode S hs]
  exact hv

theorem Cover.adjoint_smooth (U : Cover Q i)
    (θ : AdjointHiggsField U.principal U.principalCover)
    (a p : S.carrier) (u : S.model) :
    SmoothBase S (U.patch a ∩ (chartAt S.model p).source)
      (fun t => θ.T a t (NzLean.NonlinearHarmonicMetrics.Definition55.baseVector S p t u)) := by
  intro s hs
  let A := fun z : S.model =>
    (θ.T a (decode S s z)).comp (mfderiv JS JS (decode S s) z)
  have d : ∀ v, ContDiffAt ℝ ∞ (fun z => A z v) 0 := θ.smooth a s hs.1
  have d' := varyVector A d (chartVectorSmooth p s hs.2 u)
  have h : ContMDiffAt IS 𝓘(ℝ,H.model) ∞ (fun z => A z (chartVector S p s u z)) (encode S s s) :=
    by rw [encode_center]; exact d'.contMDiffAt
  have c : ContMDiffAt IS IS ∞ (encode S s) s := by
    have cc := centeredSmooth S s s (mem_chart_source _ _)
    rw [contMDiffAt_iff] at cc ⊢
    exact ⟨cc.1,cc.2.restrict_scalars ℝ⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (h.comp s c).congr_of_eventuallyEq
  filter_upwards [(chartAt S.model s).open_source.mem_nhds (mem_chart_source _ _),
    (chartAt S.model p).open_source.mem_nhds hs.2] with t ht ht'
  change _ = θ.T a (decode S s (encode S s t))
    (NzLean.NonlinearHarmonicMetrics.Lemma54.baseVector S s (encode S s t)
      (chartVector S p s u (encode S s t)))
  rw [decode_encode S ht,chartVector_eq p s t ht ht']

/-- Restriction of the principal field of Lemma 5.4 to any cover of
reduced frames, in the coefficient model of Lemma 5.8. -/
def Cover.adjointForm (U : Cover Q i)
    (θ : AdjointHiggsField U.principal U.principalCover) : PrincipalForm U where
  T a s := (θ.T a s).toLinearMap
  smooth := U.adjoint_smooth θ
  glue := U.adjoint_change θ

theorem Cover.adjointForm_apply (U : Cover Q i)
    (θ : AdjointHiggsField U.principal U.principalCover)
    (a s : S.carrier) (u : S.model) : (U.adjointForm θ).T a s u = θ.T a s u := rfl

/-- The underlying associated quotient in Lemma 5.4, identified
with the given geometric quotient by the common orbit map. -/
def Cover.toAssociated (U : Cover Q i) : Total U.principal Y → X.carrier :=
  Quotient.lift Q.q (by
    rintro ⟨p,y⟩ ⟨r,z⟩ ⟨g,hg,hy⟩
    exact (Q.orbits p y r z).mpr ⟨g,hg.symm,hy.symm⟩)

theorem Cover.toAssociated_bijective (U : Cover Q i) : Function.Bijective U.toAssociated := by
  constructor
  · intro w v
    obtain ⟨⟨p,y⟩,rfl⟩ := Quotient.exists_rep w
    obtain ⟨⟨r,z⟩,rfl⟩ := Quotient.exists_rep v
    intro h
    obtain ⟨g,hg,hy⟩ := (Q.orbits p y r z).mp h
    exact Quotient.sound ⟨g,hg.symm,hy.symm⟩
  · intro x
    obtain ⟨p,y,_,_,h⟩ := Q.sections x
    exact ⟨q U.principal Y (p x) (y x),h.self_of_nhds⟩

theorem Cover.associated_rep (U : Cover Q i) (a s : S.carrier)
    (hs : s ∈ U.patch a) (x : Fiber U.principal Y s) :
    U.toAssociated x.val =
      (U.F a).chart.map.symm (s,fiberCoordinate U.principal Y U.principalCover s x
        (gaugeFrameAt U.principal U.principalCover a s hs)) := by
  rw [(U.F a).inv s hs]
  exact congrArg U.toAssociated
    (coordinate_spec U.principal Y U.principalCover s x
      (gaugeFrameAt U.principal U.principalCover a s hs)).symm

/-- Equality of the signed infinitesimal actions and hence of the
induced Higgs coefficients in the two descriptions. -/
theorem Cover.inducedFamily_eq (U : Cover Q i)
    (θ : AdjointHiggsField U.principal U.principalCover)
    (a s : S.carrier) (y : Y.carrier) (u : S.model) :
    inducedFamily S H Y y (form10 S H θ.T a s) u 0 0 =
      tauG H Y ((U.adjointForm θ).T a s u) y := by
  rw [inducedFamily,form10_zero]
  exact congrArg Neg.neg (localAction_fundamental_identification H Y Q.actionHol y (θ.T a s u))

theorem Cover.inducedOperator_eq (U : Cover Q i)
    (A : PrincipalDolbeault U.principal U.principalCover)
    (θ : AdjointHiggsField U.principal U.principalCover)
    (a s : S.carrier) (hs : s ∈ U.patch a) (x : Fiber U.principal Y s) (u : S.model) :
    (inducedOperator U.principal Y U.principalCover A θ a s hs x).2 u 0 0 =
      tauG H Y ((U.adjointForm θ).T a s u)
        (fiberCoordinate U.principal Y U.principalCover s x
          (gaugeFrameAt U.principal U.principalCover a s hs)) :=
  U.inducedFamily_eq θ a s _ u

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
