import NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler
import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import NonlinearBKNMorphism.Geometry.Coupling.AssociatedGlobal

/-!
# Hamiltonian fiber frames in Kähler charts

The imaginary part of the Hermitian tensor gives the form in a
holomorphic chart. Its coefficients and their cyclic derivative come
from the Kähler hypothesis. The infinitesimal action is smooth as an
operator-valued map by taking a partial derivative of the action.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated.FiberFrame

open NonlinearHodge.PaperGeometry
open Filter Set Global
open scoped Manifold Topology ContDiff

variable {K Z : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z K]
    [LieGroup 𝓘(ℝ,Z) ∞ K]

section Chart

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [MulAction K Y]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ K Y]

local notation "IZ" => 𝓘(ℝ,Z)
local notation "IE" => 𝓘(ℝ,E)

theorem chartField_smooth (e : OpenPartialHomeomorph Y E)
    (ce : ContMDiffOn IE IE ∞ e e.source) (ci : ContMDiffOn IE IE ∞ e.symm e.target)
    (z : E) (hz : z ∈ e.target) : ContDiffAt ℝ ∞ (chartField K Z e) z := by
  let c := chartAt Z (1 : K)
  let F (s : E) (g : K) := e (g⁻¹ • e.symm s)
  let H (s : E) := F s ∘ c.symm
  have hd : ContDiffAt ℝ ∞ (Function.uncurry H) (z,c 1) := by
    have hu : ContMDiffAt 𝓘(ℝ,E × Z) IE ∞ (fun t => e.symm t.1) (z,c 1) :=
      (ci.contMDiffAt (e.open_target.mem_nhds hz)).comp (f := Prod.fst) _
        contDiffAt_fst.contMDiffAt
    have hv : ContMDiffAt 𝓘(ℝ,E × Z) IZ ∞ (fun t => c.symm t.2) (z,c 1) :=
      ((contMDiffOn_chart_symm (I := IZ) (x := (1 : K)) (n := ∞)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))).comp
          (f := Prod.snd) _ contDiffAt_snd.contMDiffAt
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := ⇑e) _ ?_ (hv.inv.smul hu)
    change ContMDiffAt IE IE ∞ e ((c.symm (c 1))⁻¹ • e.symm z)
    rw [c.left_inv (mem_chart_source _ _),inv_one,one_smul]
    exact ce.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))
  have hf : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (H s) (c 1)) z :=
    ContDiffAt.fderiv (f := H) (g := fun _ => c 1) (m := ∞) hd contDiffAt_const (by simp)
  apply hf.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hz] with t ht
  have ho := (smooth_inverse_orbit (K := K) (L := Z) (E := E) (e.symm t)).mdifferentiable
    (by simp) 1
  have he : MDifferentiableAt IE IE e ((1 : K)⁻¹ • e.symm t) := by
    rw [inv_one,one_smul]
    exact (ce.contMDiffAt (e.open_source.mem_nhds (e.map_target ht))).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt IZ IE (F t) 1 := he.comp 1 ho
  apply ContinuousLinearMap.ext
  intro a
  refine Eq.trans ?_ (coord_deriv hm a).symm
  have dh := mfderiv_comp (1 : K) he ho
  refine Eq.trans ?_ (DFunLike.congr_fun dh a).symm
  change chartField K Z e t a =
    D E E e ((1 : K)⁻¹ • e.symm t) (fundamental K Z E (e.symm t) a)
  rw [inv_one,one_smul]
  rfl

end Chart

universe u

local instance (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{u}) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  Subfibrations.realAtlasOfComplex _ _

variable {Y : ComplexManifold.{u}} {m : SuspendedMetric.Tensor Y}
    [MulAction K Y.carrier] [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,Y.model) ∞ K Y.carrier]
    (M : HamiltonianAction K Z Y.carrier Y.model) (h : SuspendedMetric.Kahler Y m)
    (model : ∀ y v w, M.form y v w = (m.eval (y,v,w)).im)
    (i : Y.carrier)

local notation "V" => Y.model
local notation "e" => chartAt Y.model i

private theorem chart_regular :
    ContDiffOn ℝ ∞ (plot h.asTwoForm (e).symm) (e).target ∧
      ∀ z ∈ (e).target, extDeriv (plot h.asTwoForm (e).symm) z = 0 :=
  h.plot_regular (e).open_target _
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ,V)) (n := ∞) (x := i)).mdifferentiableOn (by simp))

omit [LieGroup 𝓘(ℝ,Z) ∞ K] [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ K Y.carrier] in
include model in
private theorem chart_form (z a b : V) :
    plot h.asTwoForm (e).symm z ![a,b] =
      M.form ((e).symm z) (D V V (e).symm z a) (D V V (e).symm z b) := by
  rw [plot_eval,h.form_apply,model]

omit [LieGroup 𝓘(ℝ,Z) ∞ K] [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ K Y.carrier] in
include model in
private theorem chart_nonsingular (z : V) (hz : z ∈ (e).target) (a b : V)
    (he : ∀ v, plot h.asTwoForm (e).symm z ![a,v] = plot h.asTwoForm (e).symm z ![b,v]) :
    a = b := by
  let L := D V V (e).symm z
  have hs : Function.Surjective L := fun v =>
    ⟨D V V e ((e).symm z) v,chart_inverse e contMDiffOn_chart contMDiffOn_chart_symm z hz v⟩
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hs
  apply hi
  apply sub_eq_zero.mp
  by_contra h₀
  have hp : 0 < M.form ((e).symm z) (L a - L b) (Complex.I • (L a - L b)) := by
    rw [model,h.smul]
    simpa using h.positive ((e).symm z) _ h₀
  obtain ⟨v,hv⟩ := hs (Complex.I • (L a - L b))
  refine hp.ne ?_
  rw [← hv,map_sub,LinearMap.sub_apply,eq_comm,sub_eq_zero]
  exact (chart_form M h model i z a v).symm.trans ((he v).trans (chart_form M h model i z b v))

/-- All local Hamiltonian identities for the reference form and the
chosen moment map. The action can already be normalized. -/
def ofKahler : FiberFrame Z V (commutator K) :=
  ofChart M e contMDiffOn_chart contMDiffOn_chart_symm (plot h.asTwoForm (e).symm)
    (fun z _ => chart_form M h model i z)
    (fun z hz => ((chart_regular h i).1.contDiffAt ((e).open_target.mem_nhds hz)).differentiableAt
      (by simp))
    (chart_regular h i).2 (chart_nonsingular M h model i)
    (fun z hz => (chartField_smooth e contMDiffOn_chart contMDiffOn_chart_symm z hz).differentiableAt
      (by simp))
    (fun y => (smooth_inverse_orbit (K := K) (L := Z) (E := V) y).mdifferentiable (by simp) 1)
    (fun a => (smooth_adjoint_apply (K := K) a).mdifferentiable (by simp) 1)

theorem ofKahler_symplectic (z u v : V) :
    (ofKahler M h model i).W z ![u,v] =
      M.form ((e).symm z) (D V V (e).symm z u) (D V V (e).symm z v) :=
  chart_form M h model i z u v

theorem ofKahler_reg (z : V) (hz : z ∈ (e).target) :
    ContDiffAt ℝ ∞ (ofKahler M h model i).W z :=
  (chart_regular h i).1.contDiffAt ((e).open_target.mem_nhds hz)

theorem ofKahler_valid (z : V) (hz : z ∈ (e).target) : z ∈ (ofKahler M h model i).U := hz

theorem ofKahler_coefficient : (ofKahler M h model i).m = M.μ ∘ (e).symm := rfl

theorem ofKahler_action (z : V) (a : Z) :
    (ofKahler M h model i).τ z a = D V V e ((e).symm z) (fundamental K Z V ((e).symm z) a) := rfl

end NonlinearBKNMorphism.Coupling.Associated.FiberFrame

namespace NonlinearBKNMorphism.Coupling.Associated.Chart

open NonlinearHodge.PaperGeometry
open Global HamiltonianAction
open scoped Manifold ContDiff

local instance (Y : ComplexManifold) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  Subfibrations.realAtlasOfComplex _ _

variable {K Z G P Q X S A B : Type*} {Y : ComplexManifold}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [ChartedSpace Z K] [LieGroup 𝓘(ℝ,Z) ∞ K]
    [Group G] [MulAction K P] [MulAction G Q] [MulAction K Y.carrier] [MulAction G Y.carrier]
    [ContinuousSMul K Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,Y.model) ∞ K Y.carrier]
    [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A X]
    [TopologicalSpace S] [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]

local notation "V" => Y.model

/-- Assemble the associated chart with the normalized moment map.
The base component of the horizontal equation follows from the splitting. -/
def ofKahler (T : Bundle K Z Y.carrier V G P Q S X A B)
    {m : SuspendedMetric.Tensor Y} (h : SuspendedMetric.Kahler Y m)
    (model : ∀ y v w, T.M.form y v w = (m.eval (y,v,w)).im)
    (i : Y.carrier) (c : OpenPartialHomeomorph X (B × V)) (r : S → P)
    (M : B → B →L[ℝ] Z) (baseD : X → B →L[ℝ] B)
    (smooth : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B × V) ∞ c c.source)
    (invSmooth : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,A) ∞ c.symm c.target)
    (base : ∀ s, T.R.π (T.R.embed (r s)) = s)
    (represents : ∀ x ∈ c.source, T.q x =
      point G (T.R.embed (r (T.f x))) ((chartAt V i).symm (c x).2))
    (slice : ∀ x ∈ c.source, ∀ z, ((c x).1,z) ∈ c.target →
      T.f (c.symm ((c x).1,z)) = T.f x)
    (target : ∀ z ∈ c.target, z.2 ∈ (chartAt V i).target)
    (conn : ∀ x ∈ c.source, ContDiffAt ℝ ∞ M (c x).1)
    (first : ∀ x ∈ c.source, ∀ v, (D A (B × V) c x v).1 = baseD x (D A B T.f x v))
    (horizontal : ∀ x ∈ c.source, ∀ a,
      (D A (B × V) c x (T.lift x a)).2 =
        FiberFrame.chartField K Z (chartAt V i) (c x).2 (M (c x).1 (baseD x a)))
    (curvature : ∀ x ∈ c.source, ∀ a b, fields K P Z Y.carrier V (T.curv a b) (r (T.f x)) =
      action K Z Y.carrier V (FiberFrame.curvature (commutator K) M (c x).1
        (baseD x a) (baseD x b))) :
    Chart T where
  c := c
  smooth := smooth
  invSmooth := invSmooth
  r := r
  e := chartAt V i
  base := base
  represents := represents
  slice := slice
  F := FiberFrame.ofKahler (T.M.normalized T.o) h model i
  M := M
  valid _ hx := target _ (c.map_source hx)
  fiberSmooth _ hx := (mdifferentiable_chart (I := 𝓘(ℝ,V)) i).symm.mdifferentiableAt
    (target _ (c.map_source hx))
  symplectic x _ := FiberFrame.ofKahler_symplectic (T.M.normalized T.o) h model i (c x).2
  reg x hx := FiberFrame.ofKahler_reg (T.M.normalized T.o) h model i (c x).2
    (target _ (c.map_source hx))
  conn := conn
  coefficient := rfl
  baseD := baseD
  first := first
  horizontal x hx a := Prod.ext ((first x hx _).trans (congrArg (baseD x) (T.split x a)))
    (horizontal x hx a)
  curvature := curvature

end NonlinearBKNMorphism.Coupling.Associated.Chart
