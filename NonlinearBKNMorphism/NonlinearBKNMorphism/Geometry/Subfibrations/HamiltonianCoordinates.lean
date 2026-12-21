import NonlinearBKNMorphism.Geometry.Subfibrations.HamiltonianDual
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Hamiltonian fields in function coordinates

A fixed cutoff on the base makes the inverse of the vertical contraction
into an admissible linear family. The inverse agrees on a whole open set
with any vertical field whose negative contraction is the given differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Filter Set Graphs Graphs.Hamiltonian Coupling Coupling.Global Sections Bochner
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z a

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "K" => ContMDiffMap 𝓘(ℝ,V) 𝓘(ℝ,ℝ) Y ℝ ∞

set_option maxHeartbeats 1000000

variable {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)

namespace HamiltonianCoordinates

omit [T2Space Y] [SecondCountableTopology Y] [FiniteDimensional ℝ V] in
private def differential (y : Y) : K →ₗ[ℝ] V →L[ℝ] ℝ where
  toFun w := D V ℝ w y
  map_add' w b := by
    change D V ℝ (⇑w + ⇑b) y = D V ℝ w y + D V ℝ b y
    exact mfderiv_add ((w.2 y).mdifferentiableAt (by simp)) ((b.2 y).mdifferentiableAt (by simp))
  map_smul' r w := by
    change D V ℝ (r • ⇑w) y = r • D V ℝ w y
    exact const_smul_mfderiv ((w.2 y).mdifferentiableAt (by simp)) r

/-- The differential of a function on the model fiber, pulled back to
the actual vertical space. -/
def pull (e : OpenPartialHomeomorph X (S × Y)) (x : X) :
    K →ₗ[ℝ] Module.Dual ℝ (verticalSpace B V P.f x) where
  toFun w := (differential (e x).2 w).toLinearMap.comp
    ((D E V (fun x => (e x).2) x).toLinearMap.comp (verticalSpace B V P.f x).subtype)
  map_add' w b := by
    rw [map_add]
    rfl
  map_smul' r w := by
    rw [map_smul]
    rfl

/-- The Hamiltonian field before applying the common cutoff. -/
def raw (e : OpenPartialHomeomorph X (S × Y)) (x : X) : K →ₗ[ℝ] TangentSpace IX x :=
  (verticalSpace B V P.f x).subtype.comp
    ((negativeDual P g H x).symm.toLinearMap.comp (pull P e x))

theorem vertical (e : OpenPartialHomeomorph X (S × Y)) (x : X) (w : K) :
    D E B P.f x (raw P g H e x w) = 0 :=
  ((negativeDual P g H x).symm (pull P e x w)).property

include tr

theorem second {x : X} (hx : P.f x ∈ U) :
    ContMDiffAt IX IV ∞ (fun x => (e x).2) x := by
  have ht : x ∈ e.source := by rwa [tr.source_eq]
  exact (RelativeCover.smooth_second tr).contMDiffAt (e.open_source.mem_nhds ht)

theorem equation {x : X} (hx : P.f x ∈ U) (w : K) (v : E) (hv : D E B P.f x v = 0) :
    D E ℝ (fun z => w (e z).2) x v =
      -val (connectionTwo g H) x ![raw P g H e x w,v] := by
  let r := fun z : X => (e z).2
  have h := mfderiv_comp x ((w.2 (r x)).mdifferentiableAt (by simp))
    ((second P tr hx).mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h v).trans ?_
  exact LinearMap.congr_fun ((negativeDual P g H x).apply_symm_apply (pull P e x w)).symm ⟨v,hv⟩

/-- The inverse reads any representative, independently of additive constants. -/
theorem reads {z : S} (hz : z ∈ U) (w : K) (A : {x : X // P.f x = z} → E)
    (hv : ∀ x, D E B P.f x.val (A x) = 0)
    (hd : ∀ o, D V ℝ w o = (RealFiber.sliceOfTrivialization P g H tr hz).contraction A o) :
    ∀ x : {x : X // P.f x = z}, raw P g H e x.val w = A x := by
  intro x
  obtain ⟨o,rfl⟩ := (RealFiber.equiv P tr hz).surjective x
  let i := RealFiber.incl e z
  let t := RealFiber.equiv P tr hz o
  have he : P.f (i o) ∈ U := by
    rw [show P.f (i o) = z from t.property]
    exact hz
  have hu : (⇑w ∘ fun x : X => (e x).2) ∘ i = w := by
    funext b
    change w (e (e.symm (z,b))).2 = w b
    rw [e.right_inv (RealFiber.in_target P tr hz b)]
  have hg := mfderiv_comp o (((w.2 _).comp _ (second P tr he)).mdifferentiableAt (by simp))
    (((RealFiber.smooth P tr hz) o).mdifferentiableAt (by simp))
  have hm := congrArg (fun f : Y → ℝ => D V ℝ f o) hu
  let u : verticalSpace B V P.f (i o) := ⟨raw P g H e (i o) w,vertical P g H e _ _⟩
  let a : verticalSpace B V P.f (i o) := ⟨A t,hv t⟩
  have eq : u = a := by
    apply (negativeDual P g H (i o)).injective
    ext b
    obtain ⟨v,rfl⟩ := (RealFiber.vertical P tr hz o).surjective b
    refine (equation P g H tr he w _ (RealFiber.vertical_mem P tr hz o v)).symm.trans ?_
    exact (DFunLike.congr_fun hg.symm v).trans
      ((DFunLike.congr_fun hm v).trans (DFunLike.congr_fun (hd o) v))
  exact congrArg Subtype.val eq

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]

local instance : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance : IsManifold 𝓘(ℝ,D) ∞ M := realBaseSmooth D M
local notation "IM" => 𝓘(ℝ,D)

theorem regular (y : M) (a : M → K)
    (ha : ∀ v, ContMDiffAt ((IV).prod IM) IR ∞ (fun t : Y × M => a t.2 t.1) (v,y))
    (x : X) (hx : P.f x ∈ U) :
    ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞
      (fun t : M × X => (⟨t.2,raw P g H e t.2 (a t.1)⟩ : TangentBundle IX X)) (y,x) := by
  refine hamiltonian_smooth P g H (f := fun t => a t.1 (e t.2).2)
    (A := fun t => raw P g H e t.2 (a t.1)) ?_ ?_
  · exact (ha (e x).2).comp (y,x) (f := fun t : M × X => ((e t.2).2,t.1))
      (((second P tr hx).comp (y,x) contMDiffAt_snd).prodMk contMDiffAt_fst)
  · filter_upwards [(P.smooth.continuous.comp continuous_snd).continuousAt.eventually
      (tr.open_base.eventually_mem hx)] with p hp
    exact ⟨vertical P g H e _ _,(((a p.1).2 _).comp _ (second P tr hp)).mdifferentiableAt
      (by simp),equation P g H tr hp (a p.1)⟩

theorem smooth (w : K) (x : X) (hx : P.f x ∈ U) :
    ContMDiffAt IX ((IX).prod IX) ∞
      (fun t => (⟨t,raw P g H e t w⟩ : TangentBundle IX X)) x := by
  have h := regular (D := B) (M := S) P g H tr (P.f x) (fun _ : S => w)
    (fun v => (w.2 v).comp _ contMDiffAt_fst) x hx
  exact h.comp x (f := fun t : X => (P.f x,t)) (contMDiffAt_const.prodMk contMDiffAt_id)

end HamiltonianCoordinates

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]

local instance : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance : IsManifold 𝓘(ℝ,D) ∞ M := realBaseSmooth D M
local notation "IM" => 𝓘(ℝ,D)

open HamiltonianCoordinates VectorField

/-- One fixed open neighborhood and one linear family work for all smooth
functions on the fiber and for all jointly smooth parameter germs. -/
theorem hamiltonian_coordinates (m : FiberComoment B V P.f) (h : FullDomain g H m)
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e) {s : S} (hs : s ∈ U) :
    ∃ (O : Set S) (F : (x : X) → K →ₗ[ℝ] TangentSpace IX x),
      IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
      (∀ w, m.Admissible (fun x => F x w) s) ∧
      (∀ z, z ∈ O → ∀ (hu : z ∈ U) (w : K) (A : {x : X // P.f x = z} → E),
        (∀ x, Global.D E B P.f x.val (A x) = 0) →
        (∀ o, Global.D V ℝ w o = (RealFiber.sliceOfTrivialization P g H tr hu).contraction A o) →
        ∀ x : {x : X // P.f x = z}, F x.val w = A x) ∧
      ∀ (y : M) (a : M → K),
        (∀ v, ContMDiffAt ((IV).prod IM) IR ∞ (fun t : Y × M => a t.2 t.1) (v,y)) →
        ∀ (x : X), P.f x ∈ O →
          ContMDiffAt ((IM).prod IX) (ModelWithCorners.tangent IX) ∞
            (fun t : M × X => (⟨t.2,F t.2 (a t.1)⟩ : TangentBundle IX X)) (y,x) := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ,B)) s).mem_iff.mp (tr.open_base.mem_nhds hs)
  obtain ⟨O,hO,ho,hso⟩ := mem_nhds_iff.mp ((tr.open_base.eventually_mem hs).and b.eventuallyEq_one)
  have sub : O ⊆ U := fun _ hz => (hO hz).1
  let F (x : X) := b (P.f x) • raw P g H e x
  have eq (x : X) (hx : P.f x ∈ O) (w : K) : F x w = raw P g H e x w := by
    change b (P.f x) • raw P g H e x w = _
    rw [show b (P.f x) = 1 from (hO hx).2,one_smul]
  refine ⟨O,F,ho,hso,sub,?_,?_,?_⟩
  · intro w
    let A : (x : X) → TangentSpace IX x := fun x => raw P g H e x w
    have restrict (t : S) :
        FiberComoment.along P.f (fun x => F x w) t = b t • FiberComoment.along P.f A t := by
      funext x
      change b (P.f x.val) • (A x.val : E) = b t • (A x.val : E)
      rw [x.property]
    intro x _
    rw [restrict]
    by_cases hx : P.f x ∈ tsupport b
    · refine ⟨(b.contMDiffAt.comp x (P.smooth x)).smul_section
        (HamiltonianCoordinates.smooth P g H tr w x (hb hx)),(m.space _).smul_mem _ ?_⟩
      apply h.includes (P.f x) A
      · intro v hv
        exact ⟨HamiltonianCoordinates.smooth P g H tr w v (hv ▸ hb hx),vertical P g H e _ _⟩
      · refine ⟨fun v => w (e v).2,?_⟩
        intro v hv
        have hU : P.f v ∈ U := hv ▸ hb hx
        exact ⟨(w.2 _).comp _ (second P tr hU),equation P g H tr hU w⟩
    · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
      constructor
      · have hzero : ContMDiffAt IX ((IX).prod IX) ∞
            (fun y => (⟨y,0⟩ : TangentBundle IX X)) x :=
          Bundle.contMDiff_zeroSection ℝ (fun y : X => TangentSpace IX y) x
        apply hzero.congr_of_eventuallyEq
        filter_upwards [hz.comp_tendsto (P.smooth.continuous.continuousAt (x := x))] with y hy
        simp only [F,show b (P.f y) = 0 from hy,zero_smul,LinearMap.zero_apply]
      · rw [show b (P.f x) = 0 from hz.eq_of_nhds,zero_smul]
        exact (m.space _).zero_mem
  · intro z hz hu w A hv hd x
    exact (eq x.val (by rw [x.property]; exact hz) w).trans (reads P g H tr hu w A hv hd x)
  · intro y a ha x hx
    apply (regular P g H tr y a ha x (sub hx)).congr_of_eventuallyEq
    filter_upwards [(P.smooth.continuous.comp continuous_snd).continuousAt.eventually
      (ho.eventually_mem hx)] with p hp
    exact congrArg (fun v => (⟨p.2,v⟩ : TangentBundle IX X)) (eq p.2 hp (a p.1))

end NonlinearBKNMorphism.Subfibrations.Cartesian
