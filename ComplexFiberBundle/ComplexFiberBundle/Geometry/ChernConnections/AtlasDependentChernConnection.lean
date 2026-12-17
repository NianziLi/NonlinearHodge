import ComplexFiberBundle.Geometry.ChernConnections.UniquenessOfChernConnection

noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411
open ComplexFiberBundle.Geometry.ChernConnections.Canonical

namespace ComplexFiberBundle.Geometry.ChernConnections.Translation

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

local notation "IR" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℂ,ℂ)
local notation "IT" => 𝓘(ℝ,ℂ × ℂ)
local notation "IP" => (ModelWithCorners.prod IR IR)
local notation "Fc" => FiberCoordinate ℂ ℂ

open Complex

def g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • (reCLM.smulRight reCLM + imCLM.smulRight imCLM)

theorem g_apply (u v : ℂ) : g u v = 2 * (u.re * v.re + u.im * v.im) := rfl

theorem g_pos {v : ℂ} (h : v ≠ 0) : 0 < g v v := by
  rw [g_apply]
  exact mul_pos (by norm_num) (normSq_pos.mpr h)

def J (e : Fc) (z : ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ e.map.symm z

lemma inCoords (e : Fc) (a b : ℂ) :
    metricIn e (fun _ => g) a b = fun z => g (J e z a) (J e z b) := by
  funext z
  unfold metricIn
  rw [mfderiv_eq_fderiv]
  rfl

lemma jacSmooth (e : Fc) {z : ℂ} (hz : z ∈ e.map.target) :
    ContDiffAt ℝ ∞ (J e) z :=
  (contMDiffAt_iff_contDiffAt.mp (e.inverse_smooth z hz)).fderiv_right (by simp)

lemma metricSmooth (e : Fc) (a b : ℂ) {z : ℂ} (hz : z ∈ e.map.target) :
    ContDiffAt ℝ ∞ (metricIn e (fun _ => g) a b) z := by
  rw [inCoords]
  have ha := (jacSmooth e hz).clm_apply (contDiffAt_const (c := a))
  have hb := (jacSmooth e hz).clm_apply (contDiffAt_const (c := b))
  exact (g.contDiff.contDiffAt.comp z ha).clm_apply hb

lemma jacMul (e : Fc) {z : ℂ} (hz : z ∈ e.map.target) (a : ℂ) :
    J e z a = a * J e z 1 := by
  have hd := mdifferentiableAt_iff_differentiableAt.mp (e.inverse_holomorphic z hz)
  unfold J
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  let L : ℂ →L[ℂ] ℂ := fderiv ℂ e.map.symm z
  change L a = a • L 1
  rw [← map_smul L,smul_eq_mul,mul_one]

def area (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

lemma areaMetric (e : Fc) {z : ℂ} (hz : z ∈ e.map.target) (v w : ℂ) :
    metricIn e (fun _ => g) (I • v) w =ᶠ[𝓝 z]
      fun t => area v w * metricIn e (fun _ => g) 1 1 t := by
  filter_upwards [e.map.open_target.mem_nhds hz] with t ht
  rw [inCoords,inCoords]
  dsimp only
  rw [jacMul e ht (I • v),jacMul e ht w]
  simp only [area,g_apply,smul_eq_mul,mul_re,mul_im,I_re,I_im]
  ring

lemma areaDerivative (e : Fc) {z : ℂ} (hz : z ∈ e.map.target) (v w : ℂ) :
    fderiv ℝ (metricIn e (fun _ => g) (I • v) w) z =
      area v w • fderiv ℝ (metricIn e (fun _ => g) 1 1) z := by
  have hd := ((metricSmooth e 1 1 hz).differentiableAt (by simp)).hasFDerivAt
  exact ((hd.const_smul (area v w)).congr_of_eventuallyEq (areaMetric e hz v w)).fderiv

lemma realExpansion (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L I := by
  have h : v = v.re • (1:ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  exact (congrArg L h).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

def flat : KahlerMetric ℂ ℂ where
  tensor := fun _ => g
  symmetric _ a b := by rw [g_apply,g_apply]; ring
  positive _ _ h := g_pos h
  hermitian _ a b := by simp only [g_apply,smul_eq_mul,I_mul_re,I_mul_im]; ring
  smooth e a b z hz := (metricSmooth e a b hz).contDiffWithinAt
  closed e z hz u v w := by
    rw [areaDerivative e hz,areaDerivative e hz,areaDerivative e hz]
    simp only [smul_apply,smul_eq_mul,realExpansion _ u,
      realExpansion _ v,realExpansion _ w,area]
    ring

open Complex NonlinearHodge.PaperGeometry.MultiComplexRegularity

/-- A translation field in a general fibre coordinate is the complex
differential of that coordinate applied to the constant velocity. -/
lemma holTranslation (a : ℂ) : HolomorphicField (fun _ : ℂ => a) := by
  intro e z hz
  have hd : DifferentiableOn ℂ e.map e.map.source :=
    fun x hx => (mdifferentiableAt_iff_differentiableAt.mp
      (e.holomorphic x hx)).differentiableWithinAt
  have h₁ := (differentiableOn_contDiffOn_complex e.map.open_source hd).contDiffAt
    (e.map.open_source.mem_nhds (e.map.map_target hz))
  have h₂ := mdifferentiableAt_iff_differentiableAt.mp (e.inverse_holomorphic z hz)
  have h₃ : ContDiffAt ℂ ∞ (fderiv ℂ e.map) (e.map.symm z) := h₁.fderiv_right (by simp)
  have h₄ : DifferentiableAt ℂ (fun t => fderiv ℂ e.map (e.map.symm t) a) z :=
    (((h₃.differentiableAt (by simp)).comp z h₂).clm_apply (differentiableAt_const a))
  apply h₄.congr_of_eventuallyEq
  filter_upwards [e.map.open_target.mem_nhds hz] with t ht
  unfold fieldIn
  have h₅ := mdifferentiableAt_iff_differentiableAt.mp
    (e.holomorphic (e.map.symm t) (e.map.map_target ht))
  rw [mfderiv_eq_fderiv,(h₅.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

lemma jac_field (e : Fc) (a : ℂ) {z : ℂ} (hz : z ∈ e.map.target) :
    J e z (fieldIn e (fun _ => a) z) = a := by
  have hy := e.map.map_target hz
  have hf := contMDiffAt_iff_contDiffAt.mp (e.smooth (e.map.symm z) hy)
  have hi := contMDiffAt_iff_contDiffAt.mp (e.inverse_smooth z hz)
  have heq := e.map.right_inv hz
  have hi' := (hi.differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt e.map.symm (fderiv ℝ e.map.symm z) (e.map (e.map.symm z)) := by
    rw [heq]
    exact hi'
  have hh := (ht.comp (e.map.symm z)
    (show HasFDerivAt e.map (fderiv ℝ e.map (e.map.symm z)) (e.map.symm z) from
      (hf.differentiableAt (by simp)).hasFDerivAt))
  have he : (e.map.symm ∘ e.map) =ᶠ[𝓝 (e.map.symm z)] id := by
    filter_upwards [e.map.open_source.mem_nhds hy] with t ht
    exact e.map.left_inv ht
  have ha := hh.unique ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq he)
  unfold J fieldIn
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L a) ha

/-- Differentiate D(e⁻¹)·A = a, then interchange the two real
derivative directions using symmetry of the second derivative. -/
lemma jac_transport (e : Fc) (a : ℂ) {z : ℂ} (hz : z ∈ e.map.target) (u : ℂ) :
    let A := fieldIn e (fun _ => a)
    fderiv ℝ (J e) z (A z) u = -(J e z (fderiv ℝ A z u)) := by
  let A := fieldIn e (fun _ => a)
  have hd : DifferentiableAt ℝ A z := (holTranslation a e z hz).restrictScalars ℝ
  have hJ := ((jacSmooth e hz).differentiableAt (by simp)).hasFDerivAt
  have he : (fun t => J e t (A t)) =ᶠ[𝓝 z] (fun _ => a) := by
    filter_upwards [e.map.open_target.mem_nhds hz] with t ht
    exact jac_field e a ht
  have h := (hJ.clm_apply hd.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) a z).congr_of_eventuallyEq he)
  have eq : J e z (fderiv ℝ A z u) + fderiv ℝ (J e) z u (A z) = 0 :=
    congrArg (fun M : ℂ →L[ℝ] ℂ => M u) h
  have hs : ∀ v w : ℂ, fderiv ℝ (J e) z v w = fderiv ℝ (J e) z w v :=
    (contMDiffAt_iff_contDiffAt.mp (e.inverse_smooth z hz)).isSymmSndFDerivAt (by simp)
  exact (hs (A z) u).trans (eq_neg_of_add_eq_zero_right eq)

lemma killsTranslation (a : ℂ) : KillingField flat (fun _ => a) := by
  intro e z hz p q
  let A := fieldIn e (fun _ => a)
  have hj := ((jacSmooth e hz).differentiableAt (by simp)).hasFDerivAt
  have dh (u : ℂ) : HasFDerivAt (fun t => J e t u)
      ((fderiv ℝ (J e) z).flip u) z :=
    (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp z hj
  have df := ((g.hasFDerivAt.comp z (dh p)).clm_apply (dh q)).fderiv
  change fderiv ℝ (metricIn e (fun _ => g) p q) z (A z) +
      metricIn e (fun _ => g) (fderiv ℝ A z p) q z +
      metricIn e (fun _ => g) p (fderiv ℝ A z q) z = 0
  rw [inCoords,inCoords,inCoords]
  erw [df]
  change g (J e z p) (fderiv ℝ (J e) z (A z) q) +
       g (fderiv ℝ (J e) z (A z) p) (J e z q) +
       g (J e z (fderiv ℝ A z p)) (J e z q) +
       g (J e z p) (J e z (fderiv ℝ A z q)) = 0
  have eq (u : ℂ) : fderiv ℝ (J e) z (A z) u = -(J e z (fderiv ℝ A z u)) :=
    jac_transport e a hz u
  rw [eq,eq,map_neg,map_neg,neg_apply]
  abel

def translations : Submodule ℝ (ℂ → ℂ) where
  carrier := {u | ∃ r : ℝ, u = fun _ => (r:ℂ)}
  zero_mem' := ⟨0,by funext; simp⟩
  add_mem' := by
    rintro u v ⟨r,rfl⟩ ⟨s,rfl⟩
    exact ⟨r+s,by funext; simp⟩
  smul_mem' := by
    rintro r u ⟨s,rfl⟩
    exact ⟨r*s,by funext; simp [Complex.real_smul]⟩

def realLine : Symmetries flat where
  space := translations
  holomorphic := by
    rintro ⟨u,⟨r,rfl⟩⟩
    exact holTranslation r
  killing := by
    rintro ⟨u,⟨r,rfl⟩⟩
    exact killsTranslation r
  direct := by
    rintro ⟨u,⟨r,rfl⟩⟩ ⟨s,hs⟩
    have hr : r = 0 := by
      simpa [smul_eq_mul] using congrArg Complex.im (congrFun hs 0)
    apply Subtype.ext
    funext
    simp [hr]

abbrev projection : ℂ × ℂ → ℂ := Prod.fst

def shift (c : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℝ ℂ ℂ + c • ContinuousLinearMap.fst ℝ ℂ ℂ)

theorem shift_apply (c : ℂ) (x : ℂ × ℂ) : shift c x = (x.1,x.2+c*x.1) := rfl

def shiftEquiv (c : ℂ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun := shift c
  invFun := shift (-c)
  left_inv x := by simp [shift_apply]
  right_inv x := by simp [shift_apply]
  continuous_toFun := (shift c).continuous
  continuous_invFun := (shift (-c)).continuous

abbrev Frame := FullUnitaryFrame (E := ℂ × ℂ) (B := ℂ) (V := ℂ) (Y := ℂ) projection

def frame (c : ℂ) : Frame where
  map := (shiftEquiv c).toOpenPartialHomeomorph
  base := univ
  source_iff _ := Iff.rfl
  target_iff _ := Iff.rfl
  over _ _ := rfl
  smooth := by
    let p : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
    let q : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ + c • p
    exact (p.contDiff.contMDiff.prodMk q.contDiff.contMDiff).contMDiffOn
  inverse_smooth := by
    have h : ContMDiff IP IT ∞ (fun p : ℂ × ℂ => (p.1,p.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact ((shift (-c)).contDiff.contMDiff.comp h).contMDiffOn

lemma frameDeriv (c : ℂ) (x : ℂ × ℂ) :
    (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv IT IP (frame c).map x) = shift c := by
  let p : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
  let q : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ + c • p
  have hp : MDifferentiableAt IT IR p x :=
    mdifferentiableAt_iff_differentiableAt.mpr p.differentiableAt
  have hq : MDifferentiableAt IT IR q x :=
    mdifferentiableAt_iff_differentiableAt.mpr q.differentiableAt
  have he := hp.mfderiv_prod hq
  rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv,p.hasFDerivAt.fderiv,q.hasFDerivAt.fderiv] at he
  exact he

lemma change_apply (c d s z : ℂ) :
    transition (frame c) (frame d) s z = z + (c-d)*s := by
  rw [transition_apply _ _ (show s ∈ (frame c).base from Set.mem_univ _)
    (show s ∈ (frame d).base from Set.mem_univ _)]
  change z + (-d)*s + c*s = _
  ring

lemma change_hol (c d s : ℂ) :
    MDifferentiable IZ IZ (transition (frame c) (frame d) s) := by
  have h : ⇑(transition (frame c) (frame d) s) = fun z => z + (c-d)*s :=
    funext (change_apply c d s)
  rw [h,mdifferentiable_iff_differentiable]
  exact differentiable_id.add_const _

lemma changeDeriv (c d s z : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv IR IR (transition (frame c) (frame d) s) z)
      = ContinuousLinearMap.id ℝ ℂ := by
  have h : ⇑(transition (frame c) (frame d) s) = fun z => z + (c-d)*s :=
    funext (change_apply c d s)
  rw [h,mfderiv_eq_fderiv]
  exact ((hasFDerivAt_id (𝕜 := ℝ) z).add_const ((c-d)*s)).fderiv

lemma changeDerivC (c d s z : ℂ) :
    (show ℂ →L[ℂ] ℂ from mfderiv IZ IZ (transition (frame c) (frame d) s) z)
      = ContinuousLinearMap.id ℂ ℂ := by
  have h : ⇑(transition (frame c) (frame d) s) = fun z => z + (c-d)*s :=
    funext (change_apply c d s)
  rw [h,mfderiv_eq_fderiv]
  exact ((hasFDerivAt_id (𝕜 := ℂ) z).add_const ((c-d)*s)).fderiv

lemma bundleProjection :
    NzLean.RelativelyKahlerFibrations.Definition41.IsSmoothBundleProjection
      (E := ℂ × ℂ) (B := ℂ) (Y := ℂ) (V := ℂ) projection := by
  refine ⟨inferInstance,inferInstance,inferInstance,fun s => ⟨(s,0),rfl⟩,
    contDiff_fst.contMDiff,?_⟩
  intro s
  refine ⟨univ,Set.mem_univ _,isOpen_univ,Prod.snd,id,
    contDiff_snd.contMDiff.contMDiffOn,continuous_id.continuousOn,?_,fun _ _ => rfl,fun _ _ _ => rfl⟩
  intro t _ y
  exact contDiffAt_id

def charts : UnitaryCharts (E := ℂ × ℂ) (B := ℂ) projection flat where
  projection := bundleProjection
  frames := Set.range frame
  open_base := by
    rintro ⟨A,⟨a,rfl⟩⟩
    exact isOpen_univ
  holomorphic := by
    rintro ⟨A,⟨a,rfl⟩⟩ ⟨C,⟨c,rfl⟩⟩ s _
    exact change_hol a c s
  isometry := by
    rintro ⟨A,⟨a,rfl⟩⟩ ⟨C,⟨c,rfl⟩⟩ s _ y u v
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => g (L u) (L v)) (changeDeriv a c s y)

def atlas (c : ℂ) : UnitaryAtlas charts Unit where
  frame _ := ⟨frame c,⟨c,rfl⟩⟩
  covers _ := ⟨(),Set.mem_univ _⟩

lemma push_const (c d s a : ℂ) :
    manifoldFiberPushforward (transition (frame c) (frame d) s) (fun _ => a) =
      fun _ => a := by
  funext y
  let t := transition (frame c) (frame d) s
  obtain ⟨z,rfl⟩ := t.surjective y
  rw [manifoldFiberPushforward_apply_image]
  exact congrArg (fun L : ℂ →L[ℂ] ℂ => L a) (changeDerivC c d s z)

lemma push_eq (c d s : ℂ) :
    Set.image (manifoldFiberPushforward (transition (frame c) (frame d) s))
      (realLine.space : Set (ℂ → ℂ)) = realLine.space := by
  ext u
  constructor
  · rintro ⟨v,⟨r,rfl⟩,rfl⟩
    rw [push_const]
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨fun _ => (r : ℂ),⟨r,rfl⟩,push_const c d s r⟩

lemma changeLog (c d s b : ℂ) :
    manifoldFiberRightLogDerivative (transition (frame c) (frame d)) s b =
      fun _ => (c-d)*b := by
  funext y
  obtain ⟨z,rfl⟩ := (transition (frame c) (frame d) s).surjective y
  rw [manifoldFiberRightLogDerivative_apply_image]
  have he : (fun t => transition (frame c) (frame d) t z) = (fun t => z + (c-d)*t) :=
    funext fun t => change_apply c d t z
  rw [he,mfderiv_eq_fderiv]
  let L : ℂ →L[ℝ] ℂ := (c-d) • ContinuousLinearMap.id ℝ ℂ
  have ht : HasFDerivAt (fun x => z + (c-d)*x) L s :=
    L.hasFDerivAt.const_add z
  exact congrArg (fun F : ℂ →L[ℝ] ℂ => F b) ht.fderiv

lemma compatible (c : ℂ) : KCompatible realLine (atlas c) := by
  intro i j s hs
  refine ⟨push_eq c c s,?_⟩
  intro b
  change manifoldFiberRightLogDerivative (transition (frame c) (frame c)) s
    (show ℂ from b) ∈ realLine.space
  rw [changeLog,sub_self,zero_mul]
  exact realLine.space.zero_mem

def single (c : ℂ) := (⟨atlas c,compatible c⟩ :
  {u : UnitaryAtlas charts Unit // KCompatible realLine u})

lemma inequivalent : ¬ EquivalentKCompatibleAtlases realLine (single 0) (single 1) := by
  intro h
  have hg : CompatibleOn (frame 1) (frame 0) realLine.space := (h () ()).2
  have hm := (hg 0 ⟨Set.mem_univ _,Set.mem_univ _⟩).2 (show TangentSpace IR 0 from I)
  change manifoldFiberRightLogDerivative (transition (frame 1) (frame 0)) 0 I ∈
    realLine.space at hm
  rw [changeLog,sub_zero,one_mul] at hm
  obtain ⟨r,hr⟩ := hm
  have he := congrArg Complex.im (congrFun hr 0)
  simp at he

/-- The standard product Dolbeault operator as its (0,1)-graph. -/
def productGraph (_ : ℂ × ℂ) : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
  {p | p.1.1 + I * p.2.1 = 0 ∧ p.1.2 + I * p.2.2 = 0}

/-- The two shears (indeed every complex-linear shear) give zero
vertical Dolbeault coefficient for the same operator. -/
def presentation (c : ℂ) : Presented realLine productGraph (single c) where
  operator := fun _ _ => 0
  span_mem := fun _ _ _ => (ComplexSpan realLine.space).zero_mem
  represents := by
    intro i x _ u v
    let d : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv IT IP (frame c).map x
    have he : d = shift c := frameDeriv c x
    change (u.1 + I * v.1 = 0 ∧ u.2 + I * v.2 = 0) ↔
      ((d u).1 + I * (d v).1 = 0 ∧ (d u).2 + I * (d v).2 = 0)
    rw [he,shift_apply,shift_apply]
    dsimp only
    refine and_congr_right fun h => ?_
    have hw : u.2+c*u.1+I*(v.2+c*v.1) =
        u.2+I*v.2+c*(u.1+I*v.1) := by ring
    rw [hw,h,mul_zero,add_zero]

lemma zeroR (c : ℂ) (i : Unit) (s b : ℂ) :
    (presentation c).atlas.realCoefficient realLine.direct i s b = 0 := by
  change (conjugate realLine.space realLine.direct 0).val + (0 : ℂ → ℂ) = 0
  rw [map_zero,add_zero]
  rfl

lemma regular (c : ℂ) : (presentation c).Regular := by
  intro i p hp
  apply Bundle.contMDiffWithinAt_totalSpace_iff.mpr
  refine ⟨contMDiffWithinAt_snd,?_⟩
  apply (contMDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  · filter_upwards with t
    change tangentCoordChange IR t.2 p.2 t.2
      ((presentation c).atlas.realCoefficient realLine.direct i t.1.proj t.1.snd t.2) = 0
    exact (congrArg (fun F : ℂ → ℂ => tangentCoordChange IR t.2 p.2 t.2 (F t.2))
      (zeroR c i t.1.proj t.1.snd)).trans (map_zero _)
  · change tangentCoordChange IR p.2 p.2 p.2
      ((presentation c).atlas.realCoefficient realLine.direct i p.1.proj p.1.snd p.2) = 0
    exact (congrArg (fun F : ℂ → ℂ => tangentCoordChange IR p.2 p.2 p.2 (F p.2))
      (zeroR c i p.1.proj p.1.snd)).trans (map_zero _)

/-- The whole (real) horizontal lift, in the original (s,z) coordinates. -/
def horizontal (c : ℂ) (_x : ℂ × ℂ) (b : ℂ) := (b,-(c*b))

lemma horizontal_eq (c : ℂ) : (presentation c).horizontal = horizontal c := by
  have hc := (presentation c).isChern (regular c)
  funext x b
  have hh := hc.frame () x (Set.mem_univ _) b
  rw [zeroR,Pi.zero_apply] at hh
  let T : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv IT IP (frame c).map x
  have ht : T = shift c := frameDeriv c x
  change T ((presentation c).horizontal x b) = (b,0) at hh
  rw [ht] at hh
  apply (shiftEquiv c).injective
  change shift c ((presentation c).horizontal x b) = shift c (horizontal c x b)
  rw [hh,shift_apply]
  simp [horizontal]

lemma canonical (c : ℂ) : IsChern (presentation c) (horizontal c) := by
  rw [← horizontal_eq c]
  exact (presentation c).isChern (regular c)

lemma verticalPart (c : ℂ) (x : ℂ × ℂ) (b : ℂ) :
    (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv IT IP (frame c).map x)
      (horizontal c x b) = (b,0) := by
  rw [frameDeriv,shift_apply]
  simp [horizontal]

/-- The Kähler form of the metric is exactly i dz ∧ d z̄. -/
theorem kahlerForm (z u v : ℂ) :
    (flat.tensor z (I • u) v : ℂ) =
      I * (u * (star v) - v * (star u)) := by
  change (g (I • u) v : ℂ) = _
  apply Complex.ext <;> simp [g_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> ring

/-- The complex-linear extension of the projection onto the (1,0)
part is (u,v) ↦ u + i v in the original product coordinates.
Its kernel is the standard (0,1) tangent distribution. -/
lemma productGraph_eq (x u v : ℂ × ℂ) :
    (u,v) ∈ productGraph x ↔ u + I • v = 0 := by
  change (u.1 + I*v.1 = 0 ∧ u.2 + I*v.2 = 0) ↔ _
  rw [Prod.ext_iff]
  rfl

theorem not_real : (fun _ : ℂ => I) ∉ realLine.space := by
  rintro ⟨r,h⟩
  have hh := congrArg Complex.im (congrFun h 0)
  simp at hh

/-- The canonical lift is the unique smooth Chern lift for the single
chart. Apply Proposition 4.12 with its full direct sum regularity. -/
theorem unique_lift (c : ℂ) :
    (presentation c).SplitSmooth ∧
    ∀ H, IsChern (presentation c) H ↔ H = horizontal c := by
  have h := (presentation c).split_iff.mpr (regular c)
  have hu := (uniquenessOfChernConnection (κ := Unit) (presentation c)).1.mp h
  refine ⟨h, fun H => ⟨fun hh => hu.unique hh (canonical c),?_⟩⟩
  rintro rfl
  exact canonical c

/-- Li–Sheng, Example 4.13. The same graph on the same Kähler
fibration admits two presentations with vanishing local Dolbeault
coefficients. Their canonical product lifts differ in the original
bundle, although the common change of frame preserves the real line
by pushforward. Its right logarithmic derivative does not. -/
theorem atlasDependentChernConnection :
    (∀ z u v, (flat.tensor z (I • u) v : ℂ) =
      I * (u * star v - v * star u)) ∧
    (∀ x u v, (u,v) ∈ productGraph x ↔ u + I • v = 0) ∧
    (∀ x : ℂ × ℂ, (frame 0).map x = x ∧ (frame 1).map x = (x.1,x.2+x.1)) ∧
    KCompatible realLine (atlas 0) ∧ KCompatible realLine (atlas 1) ∧
    (∀ s z, transition (frame 1) (frame 0) s z = z+s) ∧
    (∀ s, Set.image (manifoldFiberPushforward (transition (frame 1) (frame 0) s))
      (realLine.space : Set (ℂ → ℂ)) = realLine.space) ∧
    (∀ s, manifoldFiberRightLogDerivative (transition (frame 1) (frame 0)) s (1 : ℂ) =
        (fun _ => (1 : ℂ)) ∧
      manifoldFiberRightLogDerivative (transition (frame 1) (frame 0)) s I =
        (fun _ => I) ∧ (fun _ : ℂ => I) ∉ realLine.space) ∧
    ¬ EquivalentKCompatibleAtlases realLine (single 0) (single 1) ∧
    (∀ c : ℂ, (∀ s, (presentation c).operator () s = 0) ∧
      (presentation c).SplitSmooth ∧
      (∀ H, IsChern (presentation c) H ↔ H = horizontal c) ∧
      (∀ x b, (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv IT IP (frame c).map x)
        (horizontal c x b) = (b,0))) ∧
    (∀ x b, horizontal 0 x b = (b,0) ∧ horizontal 1 x b = (b,-b)) ∧
    (presentation 0).horizontal ≠ (presentation 1).horizontal := by
  refine ⟨kahlerForm, productGraph_eq, ?_, compatible 0, compatible 1,
    ?_, push_eq 1 0, ?_, inequivalent,
    fun c => ⟨fun _ => rfl, (unique_lift c).1, (unique_lift c).2, verticalPart c⟩,
    ?_, ?_⟩
  · intro x
    change shift 0 x = x ∧ shift 1 x = (x.1,x.2+x.1)
    simp [shift_apply]
  · intro s z
    simp [change_apply]
  · intro s
    refine ⟨?_, ?_, not_real⟩
    · simpa only [sub_zero,one_mul] using changeLog 1 0 s 1
    · simpa only [sub_zero,one_mul] using changeLog 1 0 s I
  · intro x b
    simp [horizontal]
  · rw [horizontal_eq, horizontal_eq]
    intro he
    have hm := congrArg (fun H : ℂ × ℂ → ℂ → ℂ × ℂ => (H (0,0) 1).2) he
    simp [horizontal] at hm

end ComplexFiberBundle.Geometry.ChernConnections.Translation
end
