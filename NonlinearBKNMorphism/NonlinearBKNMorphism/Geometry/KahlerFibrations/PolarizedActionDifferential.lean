import NonlinearBKNMorphism.Geometry.KahlerFibrations.PrincipalAxes
import NonlinearBKNMorphism.Algebra.LieTheory.OneParameterExtension
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedKillingPotentials
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactActionVelocities

noncomputable section

open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms (chart_smooth chart_derivative)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-- The identity chart of a complex Lie group, centered at zero and
viewed as a real Lie group chart. -/
def complexFrame (H : ComplexManifold.{0}) [Group H.carrier]
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] : Frame H.carrier H.model := by
  let _ : IsTopologicalGroup H.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,H.model) ∞
  let _ : IsManifold 𝓘(ℝ,H.model) ∞ H.carrier := Submersion.underlyingRealManifold
  let _ : ContMDiffMul 𝓘(ℝ,H.model) ∞ H.carrier := by
    constructor
    intro x
    have hm := contMDiff_mul 𝓘(ℂ,H.model) ∞ x
    rw [contMDiffAt_iff] at hm ⊢
    exact ⟨hm.1,hm.2.restrict_scalars ℝ⟩
  let _ : LieGroup 𝓘(ℝ,H.model) ∞ H.carrier := by
    constructor
    intro g
    have hi := contMDiff_inv 𝓘(ℂ,H.model) ∞ g
    rw [contMDiffAt_iff] at hi ⊢
    exact ⟨hi.1,hi.2.restrict_scalars ℝ⟩
  exact realFrame H.model H.carrier

variable {H : ComplexManifold.{0}} [Group H.carrier] [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]

/-- Centering the two identity charts leaves the differential unchanged. -/
theorem homInChart (hom : J →* H.carrier)
    (hs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,H.model) ∞ (fun k => hom k)) :
    ContDiffAt ℝ ∞ (fun z => (complexFrame H).read (hom ((realFrame K J).pt z))) 0 ∧
      fderiv ℝ (fun z => (complexFrame H).read (hom ((realFrame K J).pt z))) 0 =
        tangentD ℝ K H.model (fun k => hom k) 1 := by
  let c := chartAt K (1 : J)
  let d := chartAt H.model (1 : H.carrier)
  let f := fun y => d (hom (c.symm y))
  let t := fun z => z + c 1
  have ht : t 0 = c 1 := zero_add _
  have hf : ContDiffAt ℝ ∞ f (t 0) := by
    have h := chart_smooth (hs 1)
    rw [map_one] at h
    rw [ht]
    exact h
  have hd : HasFDerivAt f (tangentD ℝ K H.model (fun k => hom k) 1) (t 0) := by
    have h := chart_derivative (hs 1)
    rw [map_one] at h
    rw [ht]
    exact h
  have dt : HasFDerivAt t (ContinuousLinearMap.id ℝ K) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : K)).add_const (c 1)
  have st : ContDiffAt ℝ ∞ t 0 := contDiffAt_id.add contDiffAt_const
  exact ⟨(hf.comp 0 st).sub contDiffAt_const,((hd.comp 0 dt).sub_const (d 1)).fderiv⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous curve with zero velocity in each chart is constant.
On the preimage of a chart each level set of the coordinates is open. -/
private theorem constant_of_patch_velocity (f : ℝ → Y) (hf : Continuous f)
    (hv : ∀ c : Patch n Y, ∀ t : ℝ, f t ∈ chartSet c →
      HasDerivAt (fun s => reader c (f s)) 0 t) (t : ℝ) : f t = f 0 := by
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro a
    obtain ⟨c,_,ha⟩ := smoothPatchCover (n := n) (f a)
    let U := f ⁻¹' chartSet c
    let g := fun s => reader c (f s)
    have ho : IsOpen U := c.openImage.preimage hf
    have hd : DifferentiableOn ℝ g U :=
      fun s hs => (hv c s hs).differentiableAt.differentiableWithinAt
    have hz : EqOn (deriv g) 0 U := fun s hs => (hv c s hs).deriv
    have hn := ho.isOpen_inter_preimage_of_deriv_eq_zero hd hz {g a}
    filter_upwards [hn.mem_nhds (show a ∈ U ∩ g ⁻¹' {g a} from ⟨ha,rfl⟩)] with s hs
    exact (readSpec c hs.1).2.1.symm.trans
      ((congrArg c.param (show g s = g a from hs.2)).trans (readSpec c ha).2.1)
  exact hloc.apply_eq_of_preconnectedSpace t 0

/-- The infinitesimal action of a faithful action is injective. If a
generator vanishes, all point trajectories of its one-parameter subgroup
have zero coordinate velocity. Faithfulness forces the subgroup to be
trivial, so its initial velocity in the identity chart vanishes. -/
theorem actionDerivative_injective (C : Frame H E) (act : H → Bihol n Y)
    (one : ∀ y, (act 1).e y = y)
    (mul : ∀ g h y, (act (g*h)).e y = (act g).e ((act h).e y))
    (cont : Continuous (fun p : H × Y => (act p.1).e p.2))
    (faithful : Function.Injective (fun g => fun y => (act g).e y))
    (regular : ∀ c d : Patch n Y, ∀ x ∈ c.dom, c.param x ∈ chartSet d →
      ContDiffAt ℝ ∞ (fun p : E × Coord n =>
        reader d ((act (C.pt p.1)).e (c.param p.2))) (0,x))
    (ρ : E →ₗ[ℝ] holFields (Coord n) Y)
    (tangent : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
      fderiv ℝ (fun z => reader c ((act (C.pt z)).e (c.param x))) 0 v =
        patchField (ρ v) c x) :
    Function.Injective ρ := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  obtain ⟨γ,hγ,_⟩ := C.lineExists v
  have ht (t : ℝ) : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
  have hc : Continuous γ := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht' : Tendsto (fun s => γ (s-t) * γ t) (𝓝 t) (𝓝 (γ t)) := by
      simpa using (hγ.tend.comp (ht t)).mul_const (γ t)
    exact ht'.congr' (Eventually.of_forall fun s => by rw [← hγ.add,sub_add_cancel])
  have shift (t : ℝ) : ∀ᶠ s in 𝓝 t, γ s = C.pt (C.read (γ (s-t))) * γ t := by
    filter_upwards [(hγ.tend.comp (ht t)).eventually C.pt_read] with s hs
    rw [show C.pt (C.read (γ (s-t))) = γ (s-t) from hs,← hγ.add,sub_add_cancel]
  have trivial (t : ℝ) : γ t = 1 := by
    apply faithful
    funext y
    let f := fun s => (act (γ s)).e y
    have hf : Continuous f := cont.comp (hc.prodMk continuous_const)
    have h0 : f 0 = y := by unfold f; rw [hγ.zero,one]
    refine (constant_of_patch_velocity (n := n) f hf ?_ t).trans (h0.trans (one y).symm)
    intro c a ha
    let x := reader c (f a)
    have hx : x ∈ c.dom := (readSpec c ha).1
    let F := fun z => reader c ((act (C.pt z)).e (c.param x))
    have hs : ContDiffAt ℝ ∞ F 0 :=
      (regular c c x hx ⟨x,hx,rfl⟩).comp (f := fun z => (z,x)) (0:E)
        (contDiffAt_id.prodMk contDiffAt_const)
    have hh : HasFDerivAt F (fderiv ℝ F 0) (C.read (γ 0)) := by
      rw [hγ.zero,C.read_one]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have hzero : fderiv ℝ F 0 v = 0 := by
      rw [show fderiv ℝ F 0 v = patchField (ρ v) c x from tangent c x hx v,hv]
      unfold patchField
      exact map_zero _
    have hd : HasDerivAt (fun s => F (C.read (γ s))) 0 (a-a) := by
      rw [sub_self]
      have h := hh.comp_hasDerivAt 0 hγ.deriv
      rw [hzero] at h
      exact h
    apply (hd.comp_sub_const a a).congr_of_eventuallyEq
    filter_upwards [shift a] with s hs'
    change reader c ((act (γ s)).e y) = reader c
      ((act (C.pt (C.read (γ (s-a))))).e (c.param x))
    rw [hs',mul,show c.param x = (act (γ a)).e y from (readSpec c ha).2.1]
  exact hγ.deriv.unique ((hasDerivAt_const (0 : ℝ) (C.read 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg C.read (trivial t)))

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group H] [TopologicalSpace H]

local notation "Z" => Coord n

/-- A coordinate presentation of the Lie group of polarized
automorphisms. The image comprises precisely the biholomorphisms
admitting a holomorphic lift. The action is jointly holomorphic. -/
structure PolarizedAction (L : LineAtlas n Y ι) (C : Frame H E) where
  act : H → Bihol n Y
  one : ∀ y, (act 1).e y = y
  mul : ∀ g h y, (act (g*h)).e y = (act g).e ((act h).e y)
  cont : Continuous (fun p : H × Y => (act p.1).e p.2)
  faithful : Function.Injective (fun g => fun y => (act g).e y)
  image : ∀ f : Bihol n Y, (∃ B, HolLift L f B) ↔ ∃ g, ∀ y, (act g).e y = f.e y
  regular : ∀ c d : Patch n Y, ∀ x ∈ c.dom, c.param x ∈ chartSet d →
    ContDiffAt ℂ ∞ (fun p : E × (Coord n) => reader d ((act (C.pt p.1)).e (c.param p.2))) (0,x)

namespace PolarizedAction
variable {C : Frame H E} (A : PolarizedAction L C)

def eval (c : Patch n Y) (p : E × Z) : Z := reader c ((A.act (C.pt p.1)).e (c.param p.2))

theorem eval_reg (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    ContDiffAt ℂ ∞ (A.eval c) (0,x) :=
  A.regular c c x hx ⟨x,hx,rfl⟩

def velocity (v : E) (c : Patch n Y) (x : Z) : Z :=
  fderiv ℂ (A.eval c) (0,x) (v,0)

theorem eval_zero (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) : A.eval c (0,x) = x := by
  unfold eval
  rw [C.pt_zero,A.one]
  exact (Classical.choose_spec (patchInverse c)).1 x hx

theorem eval_slice (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) (v : E) :
    fderiv ℂ (fun z => A.eval c (z,x)) 0 v = A.velocity v c x := by
  have h := (((A.eval_reg c x hx).differentiableAt (by simp)).hasFDerivAt.comp (0:E)
    ((hasFDerivAt_id (𝕜 := ℂ) (0:E)).prodMk (hasFDerivAt_const x 0))).fderiv
  exact congrArg (fun L : E →L[ℂ] Z => L v) h

theorem velocity_law (v : E) : PoissonFieldLaw (A.velocity v) := by
  intro c d x g hx hy hg he
  have hparam := he.self_of_nhds
  have h0 : A.eval c (0,x) = x := A.eval_zero c x hx
  have h₁ : DifferentiableAt ℂ (fun z => A.eval c (z,x)) 0 :=
    ((A.eval_reg c x hx).differentiableAt (by simp)).comp (f := fun z => (z,x)) (0:E)
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have h₂ : DifferentiableAt ℂ g (A.eval c (0,x)) := by rwa [h0]
  have ht : Tendsto (fun z => (A.act (C.pt z)).e (c.param x)) (𝓝 0) (𝓝 (c.param x)) := by
    have ht := (A.cont.tendsto (1,c.param x)).comp (C.pt_lim.prodMk_nhds tendsto_const_nhds)
    simpa only [Function.comp_def,A.one] using ht
  have hp : Tendsto (fun z => A.eval c (z,x)) (𝓝 0) (𝓝 x) := by
    simpa only [h0] using h₁.continuousAt.tendsto
  have hq : Tendsto (fun z => g (A.eval c (z,x))) (𝓝 0) (𝓝 (g x)) := hg.continuousAt.tendsto.comp hp
  have eq : g ∘ (fun z => A.eval c (z,x)) =ᶠ[𝓝 0] fun z => A.eval d (z,g x) := by
    filter_upwards [ht.eventually (c.openImage.eventually_mem ⟨x,hx,rfl⟩),
      hp.eventually he,hq.eventually (d.openDom.eventually_mem hy)] with z hz hz' hz''
    have hs : (A.act (C.pt z)).e (c.param x) = d.param (g (A.eval c (z,x))) :=
      (readSpec c hz).2.1.symm.trans hz'
    change g (A.eval c (z,x)) = reader d ((A.act (C.pt z)).e (d.param (g x)))
    rw [← hparam,hs]
    exact ((Classical.choose_spec (patchInverse d)).1 _ hz'').symm
  have hd := fderiv_comp (𝕜 := ℂ) (0:E) h₂ h₁
  rw [eq.fderiv_eq,h0] at hd
  rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv,← A.eval_slice c x hx,← A.eval_slice d _ hy,hd]
  rfl

theorem velocity_hol (v : E) (c : Patch n Y) :
    ContDiffOn ℂ ∞ (A.velocity v c) c.dom := by
  intro x hx
  have h := (A.eval_reg c x hx).fderiv_right (m := ∞) (by simp)
  exact ((h.comp (f := fun z => (0,z)) x (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
    contDiffAt_const).contDiffWithinAt

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

def vector (v : E) : holFields Z Y :=
  (field_of_patches _ (A.velocity_law v) (A.velocity_hol v)).exists.choose

theorem vector_eval (v : E) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    patchField (A.vector v) c x = A.velocity v c x :=
  (field_of_patches _ (A.velocity_law v) (A.velocity_hol v)).exists.choose_spec c x hx

/-- The infinitesimal action as an actual complex linear map to
global holomorphic tangent fields. -/
def rho : E →ₗ[ℂ] holFields Z Y where
  toFun := A.vector
  map_add' := by
    intro v w
    apply patch_ext
    intro c x hx
    rw [patch_add,A.vector_eval _ _ _ hx,A.vector_eval _ _ _ hx,A.vector_eval _ _ _ hx]
    unfold velocity
    rw [show (v+w,(0 : Z)) = (v,(0 : Z)) + (w,0) from Prod.ext rfl (add_zero _).symm,map_add]
  map_smul' := by
    intro z v
    apply patch_ext
    intro c x hx
    have h : patchField (z • A.vector v) c x = z • patchField (A.vector v) c x :=
      map_smul (fderiv ℂ (reader c ∘ (chartAt Z (c.param x)).symm)
        (chartAt Z (c.param x) (c.param x))) z ((A.vector v).val (c.param x))
    rw [RingHom.id_apply,h,A.vector_eval _ _ _ hx,A.vector_eval _ _ _ hx]
    unfold velocity
    rw [show (z • v,(0 : Z)) = z • (v,(0 : Z)) from Prod.ext rfl (smul_zero _).symm,map_smul]

theorem rho_tangent (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) (v : E) :
    fderiv ℝ (fun z => reader c ((A.act (C.pt z)).e (c.param x))) 0 v =
      patchField (A.rho v) c x := by
  have h : DifferentiableAt ℂ (fun z => A.eval c (z,x)) 0 :=
    ((A.eval_reg c x hx).differentiableAt (by simp)).comp (f := fun z => (z,x)) (0:E)
      (differentiableAt_id.prodMk (differentiableAt_const x))
  change fderiv ℝ (fun z => A.eval c (z,x)) 0 v = patchField (A.vector v) c x
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv,A.vector_eval _ _ _ hx]
  exact A.eval_slice c x hx v

end PolarizedAction
end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end
