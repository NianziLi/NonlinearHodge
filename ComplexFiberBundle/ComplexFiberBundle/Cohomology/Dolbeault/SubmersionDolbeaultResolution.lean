import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultPoincare
import ComplexFiberBundle.Geometry.ComplexBundles.ExteriorCalculus
import ComplexFiberBundle.Geometry.DolbeaultOperators.CanonicalDbarMatrix

/-! # Local exactness of the actual vertical Hom Dolbeault complex -/

noncomputable section

open CategoryTheory Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault HolomorphicKernel SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "W" => (B →L[ℂ] B × V)
local notation "Amb" => Ambient (E := E) (B := B) f
local notation "P" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

/-- On an adapted chart, the primitive for a closed form can be chosen
with vertical values. -/
theorem exists_verticalMatrix_primitive (hinv : k.InverseHolomorphic) (O : Opens X)
    (r : Section k.smoothOneForms O) (closed : k.exteriorDbar hinv O r = 0)
    (i : ι) (x : O) (hi : x.val ∈ U.U i) :
    ∃ J : Set (B × V), IsOpen J ∧ k.chart i x.val ∈ J ∧
      J ⊆ ((k.chart i).target ∩ (k.chart i).symm ⁻¹' O) ∧
      ∃ M : (B × V) → W, ContDiff ℝ ∞ M ∧ (∀ z b, (M z b).1 = 0) ∧
        ∀ z ∈ J, ∀ v, LocalDolbeault.dbar M z v = k.oneFormMatrix O r.val i z v := by
  let e := k.chart i
  let D := e.target ∩ e.symm ⁻¹' O
  have oD : IsOpen D := e.isOpen_inter_preimage_symm O.isOpen
  have hs : x.val ∈ e.source := (k.source i).symm ▸ hi
  have hxD : e x.val ∈ D := by
    refine ⟨e.map_source hs,?_⟩
    change e.symm (e x.val) ∈ O
    rw [e.left_inv hs]
    exact x.property
  let A (z : B × V) : TangentForms.AntiOne (B × V) W :=
    { toFun := k.oneFormMatrix O r.val i z
      map_add' := (k.oneFormMatrix O r.val i z).map_add
      map_smul' := k.oneFormMatrix_smul O r.val i z }
  have point (z : B × V) (hz : z ∈ D) :
      ∃ y : O, y.val ∈ U.U i ∧ e y.val = z :=
    by
      refine ⟨⟨e.symm z,hz.2⟩,?_,e.right_inv hz.1⟩
      change e.symm z ∈ (U.U i : Set X)
      rw [← k.source i]
      exact e.map_target hz.1
  have smooth (v : B × V) : ContDiffOn ℝ ∞ (fun z => A z v) D := by
    intro z hz
    obtain ⟨y,hy,eq⟩ := point z hz
    rw [← eq]
    exact ((k.contDiffAt_oneFormMatrix O r i y hy).clm_apply contDiffAt_const).contDiffWithinAt
  have closedA (z : B × V) (hz : z ∈ D) (u v : B × V) :
      LocalDolbeault.dbarOne (fun y w => A y w) z u v = 0 := by
    obtain ⟨y,hy,eq⟩ := point z hz
    have rawZero : k.exteriorRaw O r y = 0 :=
      congrArg (fun s : Section k.smoothTwoForms O => s.val y) closed
    rw [← eq]
    change k.exteriorMatrix O r i (k.chart i y.val) u v = 0
    rw [← k.exteriorRaw_matrix hinv O r i y hy, rawZero]
    exact (k.packCoeff i ⟨y.val,hy⟩).map_zero
  obtain ⟨J,oJ,hxJ,JD,M,hM,prim⟩ :=
    LocalDolbeault.local_primitive_of_closed_form oD A smooth closedA hxD
  let vertical := (ContinuousLinearMap.inr ℂ B V).comp (ContinuousLinearMap.snd ℂ B V)
  let project := (ContinuousLinearMap.compL ℂ B (B × V) (B × V)) vertical
  let N := project ∘ M
  have smoothN : ContDiff ℝ ∞ N := (project.contDiff.restrict_scalars ℝ).comp hM
  refine ⟨J,oJ,hxJ,JD,N,smoothN,fun z b => rfl,?_⟩
  intro z hz v
  change LocalDolbeault.dbar (project ∘ M) z v = _
  rw [LocalDolbeault.dbar_holomorphic_comp (f := M) (g := project) project.differentiableAt
    (hM.differentiable (by simp) z), project.hasFDerivAt.fderiv, prim z hz v]
  apply ContinuousLinearMap.ext
  intro b
  change (0, ((k.oneFormMatrix O r.val i z v) b).2) = (k.oneFormMatrix O r.val i z v) b
  exact Prod.ext (k.oneFormMatrix_vertical O r.val i z v b).symm rfl

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A smooth vertical matrix on a single adapted chart defines a
smooth section in the intrinsic vertical Hom bundle. -/
theorem exists_sectionOfVerticalMatrix (hinv : k.InverseHolomorphic)
    (i : ι) {J : Opens X} (Ji : J ≤ U.U i)
    (M : (B × V) → W) (smooth : ContDiff ℝ ∞ M)
    (vertical : ∀ z b, (M z b).1 = 0) :
    ∃ s : Section P J, ∀ y : J,
      k.ambientMatrix J (toAmbient (E := E) (B := B) (f := f) J s.val) i (k.chart i y.val) =
        M (k.chart i y.val) := by
  let raw : Raw (TangentSequence.Coefficient (E := E) (B := B) f) J :=
    fun y => k.unpackMatrix i ⟨y.val,Ji y.property⟩ (M (k.chart i y.val))
  let s : Raw Amb J := toAmbient (E := E) (B := B) (f := f) J raw
  suffices regular : k.SmoothHomOn J s by
    refine ⟨⟨raw,regular⟩,fun y => ?_⟩
    rw [k.ambientMatrix_at J _ i y (Ji y.property)]
    exact k.pack_unpack i ⟨y.val,Ji y.property⟩ _ (vertical _)
  intro j y hj
  let a := k.chart i
  let b := k.chart j
  let g := a ∘ b.symm
  have hia : y.val ∈ a.source := (k.source i).symm ▸ Ji y.property
  have hjb : y.val ∈ b.source := (k.source j).symm ▸ hj
  have center : g (b y.val) = a y.val := congrArg a (b.left_inv hjb)
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  letI : CompleteSpace (B × V) := FiniteDimensional.complete ℂ (B × V)
  letI : CompleteSpace (W →L[ℂ] W) := FiniteDimensional.complete ℂ (W →L[ℂ] W)
  have hg : ContDiffAt ℝ ∞ g (b y.val) := by
    apply MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
    filter_upwards [k.eventually_inverse_mem J j y.property hj,
      b.open_target.mem_nhds (b.map_source hjb)] with z hz ht
    have zj : b.symm z ∈ (U.U j : Set X) := (k.source j) ▸ b.map_target ht
    have d := (k.transition_derivative hinv j i ⟨b.symm z,zj⟩ (Ji hz)).differentiableAt
    change DifferentiableAt ℂ g (b (b.symm z)) at d
    rwa [b.right_inv ht] at d
  have hT : ContDiffAt ℝ ∞ (k.matrixTransition i j) (a y.val) := by
    apply MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
    filter_upwards [k.eventually_inverse_mem (U.U j) i hj (Ji y.property),
      a.open_target.mem_nhds (a.map_source hia)] with z zj ht
    have zi : a.symm z ∈ (U.U i : Set X) := (k.source i) ▸ a.map_target ht
    have d := k.differentiableAt_matrixTransition hinv (k.homFrameTransitions hinv) i j
      ⟨a.symm z,zi⟩ zj
    change DifferentiableAt ℂ (k.matrixTransition i j) (a (a.symm z)) at d
    rwa [a.right_inv ht] at d
  have hT' : ContDiffAt ℝ ∞ (k.matrixTransition i j) (g (b y.val)) := center.symm ▸ hT
  have hTg : ContDiffAt ℝ ∞ (fun z => k.matrixTransition i j (g z)) (b y.val) :=
    hT'.comp (b y.val) hg
  have hMg : ContDiffAt ℝ ∞ (fun z => M (g z)) (b y.val) := smooth.contDiffAt.comp (b y.val) hg
  have evalHol : ContDiff ℂ ∞ (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
    contDiff_fst.clm_apply contDiff_snd
  have hM' : ContDiffAt ℝ ∞ (fun z => k.matrixTransition i j (g z) (M (g z))) (b y.val) :=
    (evalHol.restrict_scalars ℝ).comp_contDiffAt (b y.val) (hTg.prodMk hMg)
  apply hM'.congr_of_eventuallyEq
  filter_upwards [k.eventually_inverse_mem J j y.property hj,
    b.open_target.mem_nhds (b.map_source hjb)] with z hz ht
  let t : J := ⟨b.symm z,hz⟩
  have tj : t.val ∈ (U.U j : Set X) := (k.source j) ▸ b.map_target ht
  have zi : t.val ∈ (U.U i : Set X) := Ji t.property
  have eq : b t.val = z := b.right_inv ht
  have intoFrame := k.pack_unpack i ⟨t.val,zi⟩ (M (a t.val)) (vertical _)
  change k.ambientMatrix J s j z = k.matrixTransition i j (a t.val) (M (a t.val))
  rw [← eq, k.ambientMatrix_at J s j t tj, k.matrixTransition_at i j ⟨t.val,zi⟩ tj]
  rw [← intoFrame, LinearEquiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
/-- A matrix identity on the defining chart is an identity of germs. -/
theorem ambientMatrix_eq_germ_of_chartEquality (i : ι) {J : Opens X}
    (Ji : J ≤ U.U i) (M : (B × V) → W) (s : Raw Amb J)
    (eq : ∀ y : J, k.ambientMatrix J s i (k.chart i y.val) = M (k.chart i y.val))
    (y : J) :
    k.ambientMatrix J s i =ᶠ[𝓝 (k.chart i y.val)] M := by
  let e := k.chart i
  have hs : y.val ∈ e.source := (k.source i).symm ▸ Ji y.property
  filter_upwards [k.eventually_inverse_mem J i y.property (Ji y.property),
    e.open_target.mem_nhds (e.map_source hs)] with z hz ht
  let y' : J := ⟨e.symm z,hz⟩
  have atZ : e y'.val = z := e.right_inv ht
  rw [← atZ]
  exact eq y'

set_option maxHeartbeats 1200000 in
/-- The actual exterior Dolbeault complex of the vertical Hom bundle
is locally exact at degree one. -/
theorem exterior_localPrimitives (hinv : k.InverseHolomorphic)
    (O : Opens X) (r : Section k.smoothOneForms O)
    (closed : k.exteriorDbar hinv O r = 0) (x : O) :
    ∃ (J : Opens X) (_ : x.val ∈ J) (h : J ≤ O) (s : Section P J),
      k.canonicalDbar hinv J s = restrict k.smoothOneForms h r := by
  obtain ⟨i,hi⟩ := U.covers x.val
  obtain ⟨D,oD,hxD,sub,M,hM,vert,solves⟩ :=
    k.exists_verticalMatrix_primitive hinv O r closed i x hi
  let e := k.chart i
  let J : Opens X := ⟨(O : Set X) ∩ (e.source ∩ e ⁻¹' D),
    O.isOpen.inter (e.isOpen_inter_preimage oD)⟩
  have JO : J ≤ O := fun _ h => h.1
  have Ji : J ≤ U.U i := fun _ h => (k.source i).le h.2.1
  have hxJ : x.val ∈ J := ⟨x.property,(k.source i).symm ▸ hi,hxD⟩
  obtain ⟨s, matrixEq⟩ := k.exists_sectionOfVerticalMatrix hinv i Ji M hM vert
  refine ⟨J,hxJ,JO,s,?_⟩
  apply Subtype.ext
  funext y
  apply LinearMap.ext
  intro v
  let z : U.U i := ⟨y.val,Ji y.property⟩
  let T := k.totalD i z
  have inD : e y.val ∈ D := y.property.2.2
  have sd := k.oneFormMatrix_canonicalDbar_at hinv J s i y z.property
  have germ := k.ambientMatrix_eq_germ_of_chartEquality i Ji M _ matrixEq y
  rw [show (k.chart i) y.val = e y.val from rfl] at sd
  rw [LocalDolbeault.dbar_congr_germ germ] at sd
  have lhs := (DFunLike.congr_fun sd (T v)).trans (solves (e y.val) inD (T v))
  rw [k.oneFormMatrix_at J _ i y z.property,
    k.oneFormMatrix_at O r.val i ⟨y.val,JO y.property⟩ z.property] at lhs
  erw [T.symm_apply_apply] at lhs
  have eq := ((hf).coord i z).injective lhs
  apply LinearMap.ext
  intro w
  exact Subtype.ext (congrArg (fun a : Amb y.val => a w) eq)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem precomp_closed_of_localPrimitives (C : Calculus k) (h : C.ImageAnalysis)
    (lp : ∀ (O : Opens X) (r : Section C.oneForms O), C.dbar.d1 O r = 0 → ∀ x : O,
      ∃ (J : Opens X) (_ : x.val ∈ J) (l : J ≤ O)
        (a : Section (verticalForms (E := E) (B := B) (f := f) C.smoothHom) J),
        C.dbar.d0 J a = restrict C.oneForms l r)
    (O : Opens X) (r : Section C.oneForms O) (hr : C.dbar.d1 O r = 0)
    (q : k.holomorphicSequence.base.sections O) :
    (fun y : O => -((LinearMap.lcomp ℂ _ (q.val y)).comp (r.val y))) ∈
      AnalyticResolution.closedSections (X := TopCat.of X) C.dbar O := by
  apply AnalyticResolution.closed_local C.dbar h.localOne
  intro x
  obtain ⟨J,hx,l,a,ea⟩ := lp O r hr x
  refine ⟨J,hx,l,?_⟩
  let qJ := k.holomorphicSequence.base.presheaf.map (homOfLE l).op q
  let aq : Section (verticalForms (E := E) (B := B) (f := f) C.smoothHom) J :=
    ⟨fun y => (a.val y).comp (qJ.val y),
      h.precomp_smooth J ⟨toAmbient (E := E) (B := B) (f := f) J a.val,a.property⟩ qJ⟩
  let t := -(C.dbar.d0 J aq)
  have rep : restrictFn l
      (fun y : O => -((LinearMap.lcomp ℂ _ (q.val y)).comp (r.val y))) = t.val := by
    funext y
    apply LinearMap.ext
    intro v
    have dz := C.dbar_precomposition h.smoothMatrix J a qJ aq.property y v
    rw [ea] at dz
    exact (congrArg Neg.neg dz).symm
  have zero : C.dbar.d1 J t = 0 := by
    change C.dbar.d1 J (-(C.dbar.d0 J aq)) = 0
    rw [map_neg, C.dbar.square_zero, neg_zero]
  have ht : t.val ∈ AnalyticResolution.closedSections (X := TopCat.of X) C.dbar J :=
    (AnalyticResolution.mem_closedSections (X := TopCat.of X) C.dbar).2 ⟨t.property,zero⟩
  show restrictFn l (fun y : O => -((LinearMap.lcomp ℂ _ (q.val y)).comp (r.val y))) ∈
    AnalyticResolution.closedSections (X := TopCat.of X) C.dbar J
  exact rep.symm ▸ ht

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- All local analytic inputs for the full exterior Dolbeault
resolution, including precomposition on closed forms. -/
def exteriorLocalAnalysis (hinv : k.InverseHolomorphic) :
    Calculus.LocalAnalysis (k.exteriorCalculus hinv) := by
  let C := k.exteriorCalculus hinv
  let h := k.chartImageAnalysis C rfl rfl
  let lp := fun O r hr x => k.exterior_localPrimitives hinv O r hr x
  exact ⟨h.localSmooth,h.localOne,h.smoothMatrix,lp,h.precomp_smooth,
    k.precomp_closed_of_localPrimitives C h lp⟩

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas