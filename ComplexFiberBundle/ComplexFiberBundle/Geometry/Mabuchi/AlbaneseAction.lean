import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseMatsushima
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIdentityRealForm
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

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
  {om : Forms n Y}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group H] [TopologicalSpace H]

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

local notation "Z" => Coord n

/-- A Lie presentation of a closed subgroup of the biholomorphism group
with its compact-open topology. Regularity is specified before differentiating
the action, independently of any Kähler class or line bundle. -/
structure Action (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] (C : Frame H E) where
  act : H → Bihol n Y
  one : ∀ y, (act 1).e y = y
  mul : ∀ g h y, (act (g*h)).e y = (act g).e ((act h).e y)
  cont : Continuous (fun p : H × Y => (act p.1).e p.2)
  embedding : Topology.IsEmbedding (fun g => underlyingMap (act g))
  closed : ∀ f : Bihol n Y, underlyingMap f ∈ closure (Set.range (fun g => underlyingMap (act g))) →
    ∃ g, (act g).e = f.e
  regular : ∀ c d : Patch n Y, ∀ x ∈ c.dom, c.param x ∈ chartSet d →
    ContDiffAt ℂ ∞ (fun p : E × (Coord n) => reader d ((act (C.pt p.1)).e (c.param p.2))) (0,x)

namespace Action
variable {C : Frame H E} (A : Action n Y C)

theorem faithful : Function.Injective (fun g => fun y => (A.act g).e y) :=
  fun _ _ h => A.embedding.injective (ContinuousMap.ext (congrFun h))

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


variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
variable (A : Action n Y (complexFrame G))

theorem injective : Function.Injective A.rho := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  exact actionDerivative_injective (complexFrame G) A.act A.one A.mul A.cont A.faithful
    (fun c d x hx hy => (A.regular c d x hx hy).restrict_scalars ℝ) (A.rho.restrictScalars ℝ)
    A.rho_tangent


end Action
end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
