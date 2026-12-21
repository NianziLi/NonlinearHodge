import NonlinearBKNMorphism.Geometry.Correspondence.FieldDomain
import NonlinearBKNMorphism.Geometry.Correspondence.FieldGerms

/-!
# Coefficients of projectable vector fields

Start with a real-linear family of smooth vector fields on the total
space, projectable to constant base fields in the adapted charts.
Fiber holomorphicity of the second component is sufficient to realize
the fields in the coordinate Lie algebra. The component is obtained by
applying the derivative of the chart, without any choice of extension.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

open Global
open scoped Manifold

variable {ι : Type v} {M X T : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace X] [ChartedSpace M X] [IsManifold 𝓘(ℝ,M) ∞ X]
    [AddCommGroup T] [Module ℝ T]

namespace ChartFamily

variable (c : ChartFamily M X U ι) (A : T →ₗ[ℝ] ((x : X) → TangentSpace 𝓘(ℝ,M) x))

def push (a : T) (i : ι) (t : B × F) : B × F :=
  D M (B × F) (c.p i).symm (c.p i t) (A a (c.p i t))

def component : T →ₗ[ℝ] ι → B × F → F where
  toFun a i t := (c.push A a i t).2
  map_add' a b := by
    funext i t
    let L := D M (B × F) (c.p i).symm (c.p i t)
    rw [push,map_add A]
    exact congrArg Prod.snd (map_add L (A a (c.p i t)) (A b (c.p i t)))
  map_smul' r a := by
    funext i t
    let L := D M (B × F) (c.p i).symm (c.p i t)
    rw [push,map_smul A]
    exact congrArg Prod.snd (map_smul L r (A a (c.p i t)))

def Smooth : Prop :=
  ∀ a y, c.Covers y →
    ContMDiffAt 𝓘(ℝ,M) (𝓘(ℝ,M).prod 𝓘(ℝ,M)) ∞
      (fun z => (⟨z,A a z⟩ : TangentBundle 𝓘(ℝ,M) X)) y

def RelativeHol : Prop :=
  ∀ a i t, t ∈ U → DifferentiableAt ℂ (fun z => (c.push A a i (t.1,z)).2) t.2

def Projects (u : T → B) : Prop := ∀ a i t, t ∈ U → (c.push A a i t).1 = u a

theorem push_smooth (hs : c.Smooth A) (a : T) (i : ι) (ht : x ∈ U) :
    ContDiffAt ℝ ∞ (c.push A a i) x := by
  have hv := (hs a _ (c.covers i ht)).comp x (c.forward ht i)
  have h := ((c.inverse ht i).contMDiffAt_tangentMap
    (X := ⟨c.p i x,A a (c.p i x)⟩) (m := ∞) (by simp)).comp x hv
  apply contMDiffAt_iff_contDiffAt.mp
  simpa only [trivializationAt_model_space_apply] using! (Bundle.contMDiffAt_totalSpace_iff.mp h).2

theorem regular (hs : c.Smooth A) (hh : c.RelativeHol A) (a : T) (i : ι) :
    Regular U (c.component A a i) :=
  .of_holomorphic (fun _ ht => (c.push_smooth A hs a i ht).snd) (hh a i)

/-- Existence and uniqueness on the whole open domain, including
all overlapping charts of the fiber. -/
theorem realize (hs : c.Smooth A) (hh : c.RelativeHol A) {u : T → B} (hp : c.Projects A u) :
    ∃! Z : T →ₗ[ℝ] ι → functions U, ∀ a, c.Related (A a) (u a) (Z a) := by
  let Z := family (c.component A) (c.regular A hs hh)
  have h (a : T) : c.Related (A a) (u a) (Z a) := by
    intro i t ht
    have he : (u a,(Z a i).val t) = c.push A a i t :=
      Prod.ext (hp a i t ht).symm (family_value _ (c.regular A hs hh) a i ht)
    rw [he]
    exact c.dp_dq ht i _
  exact ⟨Z,h,fun W hw => LinearMap.ext fun a => (hw a).unique (h a)⟩

end ChartFamily

end NonlinearBKNMorphism.Coupling.LocalField

namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}

attribute [local instance 100] LieRing.ofAssociativeRing



namespace GeometricData

variable {m : FiberComoment B V P.f}

def lifts (H : RealConnection B V P.f) (s : S) :
    B →ₗ[ℝ] ((x : X) → TangentSpace 𝓘(ℝ,B × V) x) where
  toFun b := horizontalAxis H s (axisCoord s b)
  map_add' b e := by
    funext y
    simp only [horizontalAxis,baseAxis,axisCoord,map_add,Pi.add_apply]
  map_smul' r b := by
    funext y
    simp only [horizontalAxis,baseAxis,axisCoord,map_smul,Pi.smul_apply,RingHom.id_apply]

private theorem intrinsic_smul (x : X) (b : B) (r : ℝ) :
    intrinsic θ θbar x (r • b) = (r : ℂ) • intrinsic θ θbar x b := by
  have h : r • b = (r : ℂ) • b := RCLike.real_smul_eq_coe_smul (K := ℂ) r b
  rw [h,intrinsic,intrinsic,map_smul,map_smulₛₗ,map_smul,Complex.conj_ofReal,← smul_sub]
  exact smul_comm ((2 : ℂ)⁻¹) (r : ℂ) _

def generators (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (s : S) : B →ₗ[ℝ] ((x : X) → TangentSpace 𝓘(ℝ,B × V) x) where
  toFun b := realGenerator θ θbar s (axisCoord s b)
  map_add' b e := by
    funext y
    have he (v w : B) : intrinsic θ θbar y (v+w) =
        intrinsic θ θbar y v + intrinsic θ θbar y w := by
      simp only [intrinsic,map_add,smul_sub,smul_add]
      abel
    simp only [realGenerator,baseAxis,axisCoord,map_add,he,Pi.add_apply,realVertical,
      Submodule.coe_add,vr_add]
  map_smul' r b := by
    funext y
    simp only [realGenerator,baseAxis,axisCoord,map_smul,intrinsic_smul,Pi.smul_apply,
      RingHom.id_apply,realVertical,Submodule.coe_smul_of_tower,vr_smul,Complex.ofReal_re,
      Complex.ofReal_im,zero_smul,sub_zero]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

omit [T2Space S] [SecondCountableTopology S] in
theorem axis_derivative (s y : S) (hy : y ∈ (chartAt B s).source) (b : B) :
    D B B (chartAt B s) y (baseAxis s b y) = b := by
  let k := chartAt B s
  have hm := k.map_source hy
  have eq : k ∘ k.symm =ᶠ[𝓝 (k y)] id :=
    (k.open_target.eventually_mem hm).mono fun _ ht => k.right_inv ht
  have h := eq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k (k.symm (k y)) := by
    rw [k.left_inv hy]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (x := s) (n := ∞)).contMDiffAt
      (k.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hq := ((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (x := s) (n := ∞)).contMDiffAt
    (k.open_target.mem_nhds hm)).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hp hq,mfderiv_id] at h
  have he : D B B k (k.symm (k y)) (D B B k.symm (k y) b) = b := DFunLike.congr_fun h b
  rwa [k.left_inv hy] at he

omit [Nontrivial F] in
theorem push_projection (H : RealConnection B V P.f) (s : S)
    (c : ChartFamily (B × V) X U ι)
    (region : ∀ y, c.Covers y → P.f y ∈ (chartAt B s).source)
    (adapt : ∀ i t, t ∈ U → (chartAt B s) (P.f (c.p i t)) =
      (chartAt B s) s + axisCoord s t.1)
    (i : ι) (t : B × F) (ht : t ∈ U) (v : B × V) :
    D B B (chartAt B s) (P.f (c.p i t)) (D (B × V) B P.f (c.p i t) v) =
      axisCoord s (D (B × V) (B × F) (c.p i).symm (c.p i t) v).1 := by
  let k := chartAt B s
  let L := (D B B k s).comp (ContinuousLinearMap.fst ℝ B F)
  have h : k ∘ P.f ∘ c.p i =ᶠ[𝓝 t] fun z => k s + L z :=
    (U.isOpen.eventually_mem ht).mono fun u hu => adapt i u hu
  have he := h.mfderiv_eq (I := 𝓘(ℝ,B × F)) (I' := 𝓘(ℝ,B))
  have hk := ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (x := s) (n := ∞)).contMDiffAt
    (k.open_source.mem_nhds (region _ (c.covers i ht)))).mdifferentiableAt (by simp)
  have hp := (c.forward ht i).mdifferentiableAt (by simp)
  have hf := (H.smoothProjection (c.p i t)).mdifferentiableAt (by simp)
  have ha : D (B × F) B (fun z => k s + L z) t = L := by
    unfold D
    rw [mfderiv_eq_fderiv]
    exact (L.hasFDerivAt.const_add (k s)).fderiv
  rw [mfderiv_comp t (f := P.f ∘ (c.p i)) (g := k) hk (hf.comp t hp),mfderiv_comp t hf hp] at he
  let w := D (B × V) (B × F) (c.p i).symm (c.p i t) v
  have e : D B B k (P.f (c.p i t)) (D (B × V) B P.f (c.p i t)
      (D (B × F) (B × V) (c.p i) t w)) = L w :=
    (DFunLike.congr_fun he w).trans (DFunLike.congr_fun ha w)
  unfold w at e
  rwa [c.dp_dq ht i] at e

omit [Nontrivial F] in
theorem projects (s : S) (c : ChartFamily (B × V) X U ι)
    (region : ∀ y, c.Covers y → P.f y ∈ (chartAt B s).source)
    (adapt : ∀ i t, t ∈ U → (chartAt B s) (P.f (c.p i t)) =
      (chartAt B s) s + axisCoord s t.1) :
    c.Projects (lifts (P := P) H s) id ∧ c.Projects (generators θ θbar s) 0 := by
  have inj : Function.Injective (axisCoord (B := B) s) :=
    Function.LeftInverse.injective (g := fun a => baseAxis s a s) (center_axis s)
  constructor
  · intro a i t ht
    let b := baseAxis s (axisCoord s a) (P.f (c.p i t))
    let v : B × V := H.lift (c.p i t) b
    have h := push_projection (P := P) H s c region adapt i t ht v
    have e : D (B × V) B P.f (c.p i t) v = b := H.right _ _
    rw [e] at h
    unfold b at h
    rw [axis_derivative _ _ (region _ (c.covers i ht))] at h
    exact inj h.symm
  · intro a i t ht
    let v : B × V := realGenerator θ θbar s (axisCoord s a) (c.p i t)
    have h := push_projection (P := P) H s c region adapt i t ht v
    have e : D (B × V) B P.f (c.p i t) v = 0 :=
      (realVertical P (c.p i t) (intrinsic θ θbar (c.p i t)
        (baseAxis s (axisCoord s a) (P.f (c.p i t))))).property
    rw [e,map_zero] at h
    exact inj (h.symm.trans (map_zero (D B B (chartAt B s) s)).symm)

omit [Nontrivial F] in
/-- The two families of coefficients required by the chart construction
are uniquely determined by the original fields. -/
theorem unique_coefficients (s : S) (charts : ChartFamily (B × V) X U ι)
    (region : ∀ y, charts.Covers y → P.f y ∈ (chartAt B s).source)
    (adapted : ∀ b, m.Admissible (realGenerator θ θbar s b) s)
    (hH : charts.RelativeHol (lifts (P := P) H s))
    (hR : charts.RelativeHol (generators θ θbar s))
    (adapt : ∀ i t, t ∈ U → (chartAt B s) (P.f (charts.p i t)) =
      (chartAt B s) s + axisCoord s t.1) :
    (∃! Γ : B →ₗ[ℝ] ι → functions U, ∀ b,
      charts.Related (horizontalAxis H s (axisCoord s b)) b (Γ b)) ∧
    (∃! R : B →ₗ[ℝ] ι → functions U, ∀ b,
      charts.Related (realGenerator θ θbar s (axisCoord s b)) 0 (R b)) := by
  obtain ⟨pH,pR⟩ := projects (H := H) (θ := θ) (θbar := θbar) s charts region adapt
  exact ⟨charts.realize (lifts (P := P) H s)
    (fun _ y hy => horizontal_smooth (K := H) (region y hy) _) hH pH,
    charts.realize (generators θ θbar s)
      (fun _ y hy => (adapted _ y (region y hy)).1) hR pR⟩

/-- In the restricted comoment case, derive all local coefficients
from the smooth projectable fields of the original bundle. -/
def of_projected (hp : m.Parallel H) (he : Equivariant g m) (hr : FiberReal H m)
    (charts : ChartFamily (B × V) X U ι)
    (covers : ∀ y, P.f y = P.f x → charts.Covers y)
    (region : ∀ y, charts.Covers y → P.f y ∈ (chartAt B (P.f x)).source)
    (saturated : ∀ y, charts.Covers y → ∀ z, P.f z = P.f y → charts.Covers z)
    (i : ι) (t : B × F) (ht : t ∈ U) (point : charts.p i t = x)
    (frame : P.T10 x ≃ₗ[ℂ] F)
    (vert : ∀ v, D (B × V) (B × F) (charts.p i).symm x
      (realVertical P x v).val = (0,frame v))
    (hol : ∀ j t, t ∈ U → ∀ v : F,
      D (B × F) (B × V) (charts.p j) t (0,Complex.I • v) =
        (inducedJ P H).J (charts.p j t) (D (B × F) (B × V) (charts.p j) t (0,v)))
    (adapt : ∀ i t, t ∈ U → (chartAt B (P.f x)) (P.f (charts.p i t)) =
      (chartAt B (P.f x)) (P.f x) + axisCoord (P.f x) t.1)
    (hH : charts.RelativeHol (lifts (P := P) H (P.f x)))
    (hR : charts.RelativeHol (generators θ θbar (P.f x)))
    (adapted : ∀ b, m.Admissible (realGenerator θ θbar (P.f x) b) (P.f x))
    (curv : ∀ a b, FiberComoment.along P.f (curvatureAxis H (P.f x) a b) (P.f x) ∈
      m.space (P.f x)) :
    GeometricData g H θ θbar m x U ι := by
  have e := unique_coefficients (m := m) (P.f x) charts region adapted hH hR adapt
  exact of_domain hp he hr charts covers region saturated i t ht point frame vert hol
    e.1.exists.choose e.2.exists.choose e.1.exists.choose_spec e.2.exists.choose_spec adapted curv

end GeometricData

end NonlinearBKNMorphism.Graphs.Hamiltonian
