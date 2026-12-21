import NonlinearBKNMorphism.Cohomology.Dolbeault.CoverDolbeault
import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.CurvatureComponents
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # The curvature representative on an adapted open cover
The coefficients of the correction are evaluated from the section itself,
using the inverse chart and a frame. The local tensor formula uses the two
curvature components of Proposition 2.27. The Dolbeault coordinate rule
below is a rule for every regular section in a holomorphic frame.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.CurvatureRepresentative

open CoverDolbeault

variable {X ι : Type*} [TopologicalSpace X]
variable {F G H : X → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Charts in base–vertical order, and evaluation of a coefficient or
a coefficient-valued one-form in a local frame. In the tangent application
the component index records a base index and a vertical index. -/
structure Frames (U : OpenCover X ι) (F G : X → Type*) [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℂ (F x)] [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    (B V : Type*) [TopologicalSpace B] [TopologicalSpace V] (A : Type*) where
  chart : ι → OpenPartialHomeomorph X (B × V)
  source : ∀ i, (chart i).source = (U.U i : Set X)
  component : (i : ι) → (x : U.U i) → A → F x.val →ₗ[ℂ] ℂ
  form : (i : ι) → (x : U.U i) → A → B × V → G x.val →ₗ[ℂ] ℂ
  separates : ∀ i (x : U.U i) (p q : G x.val),
    (∀ a v, form i x a v p = form i x a v q) → p = q

variable {U : OpenCover X ι} {P : Forms F} {Q : Forms G} {T : Forms H} {A : Type*}
namespace Frames

variable (W : Frames U F G B V A)

/-- Components in chart coordinates. The value outside the open chart
target is immaterial for differentiation at points of the target. -/
def coefficient (i : ι) (s : Section P (U.U i)) (a : A) (y : B × V) : ℂ := by
  classical
  exact if hy : y ∈ (W.chart i).target then
    let p := (W.chart i).symm y
    let x : U.U i := ⟨p, by
      change (W.chart i).symm y ∈ (U.U i : Set X)
      rw [← W.source i]
      exact (W.chart i).map_target hy⟩
    W.component i x a (s.val x)
  else 0

/-- The actual antiholomorphic derivative of a scalar component of the
given section, evaluated in the chart at x. -/
def derivative (i : ι) (s : Section P (U.U i)) (x : U.U i) (a : A) :
    (B × V) →L[ℝ] ℂ :=
  LocalDolbeault.dbar (W.coefficient i s a) ((W.chart i) x.val)

/-- In a holomorphic frame, the Dolbeault operator differentiates each
coefficient. This analytic realization is required on every regular section. -/
structure Compatible (D : DolbeaultData P Q T) : Prop where
  smoothAt : ∀ i (s : Section P (U.U i)) (x : U.U i) a,
    DifferentiableAt ℝ (W.coefficient i s a) ((W.chart i) x.val)
  inFrame : ∀ i (s : Section P (U.U i)) (x : U.U i) a v,
    W.form i x a v ((D.d0 (U.U i) s).val x) = W.derivative i s x a v

/-- Directional evaluation of −(R_KS + R_A₁), with the horizontal slope
appearing both in the vertical adapted coframe and in R_A₁. -/
def componentCurvature (s : C0 P U) (slope : (i : ι) → U.U i → B → V)
    (i : ι) (x : U.U i) (a : A) (v : B × V) : ℂ :=
  CurvatureComponents.coefficientCurvature (W.coefficient i (s i) a)
    ((W.chart i) x.val) (slope i x) v

theorem componentCurvature_eq {D : DolbeaultData P Q T} (hD : W.Compatible D)
    (s : C0 P U) (slope : (i : ι) → U.U i → B → V)
    (i : ι) (x : U.U i) (a : A) (v : B × V) :
    W.componentCurvature s slope i x a v = W.derivative i (s i) x a v := by
  exact CurvatureComponents.curvature_eq_dbar (hD.smoothAt i (s i) x a) (slope i x) v

/-- The independent coordinate characterization of the paper's tensor. -/
def Represents (s : C0 P U) (slope : (i : ι) → U.U i → B → V)
    (r : (x : X) → G x) : Prop :=
  ∀ i (x : U.U i) a v, W.form i x a v (r x.val) = W.componentCurvature s slope i x a v

/-- Any tensor having the two specified curvature components restricts
to the Dolbeault derivative of the correction on each open. -/
theorem local_eq_of_represents {D : DolbeaultData P Q T} (hD : W.Compatible D)
    {s : C0 P U} {slope : (i : ι) → U.U i → B → V} {r : (x : X) → G x}
    (hr : W.Represents s slope r) (i : ι) (x : U.U i) :
    ((D.d0 (U.U i)) (s i)).val x = r x.val := by
  apply W.separates
  intro a v
  rw [hD.inFrame, hr, W.componentCurvature_eq hD]

/-- Existence and uniqueness of the global field with the geometric formula.
Gluing of the Dolbeault derivatives follows in the tangent application from
the splitting sign and holomorphy on overlaps. -/
theorem existsUnique_tensor {D : DolbeaultData P Q T} (hD : W.Compatible D)
    (s : C0 P U) (slope : (i : ι) → U.U i → B → V)
    (hglue : delta0 Q U ((bicomplex U D).dbar0 s) = 0) :
    ∃! r : (x : X) → G x, W.Represents s slope r := by
  classical
  let chartAt (x : X) := Classical.choose (U.covers x)
  have member (x : X) : x ∈ U.U (chartAt x) := Classical.choose_spec (U.covers x)
  let q := (bicomplex U D).dbar0 s
  let r (x : X) : G x := (q (chartAt x)).val ⟨x, member x⟩
  have agrees (i : ι) (x : U.U i) : r x.val = (q i).val x := by
    let z : ↥(U.U i ⊓ U.U (chartAt x.val)) := ⟨x.val, x.property, member x.val⟩
    have h := congrArg (fun t : C1 Q U => (t i (chartAt x.val)).val z) hglue
    exact sub_eq_zero.mp h
  refine ⟨r, ?_, ?_⟩
  · intro i x a v
    rw [agrees, W.componentCurvature_eq hD]
    exact hD.inFrame i (s i) x a v
  · intro r' hr'
    funext x
    exact (W.local_eq_of_represents hD hr' (chartAt x) ⟨x, member x⟩).symm

/-- Gluing follows from the overlap law for the local corrections, holomorphy
of the extension cocycle, and naturality of the Dolbeault differential. -/
theorem glues_of_splitting_cocycle (D : DolbeaultData P Q T) (s : C0 P U) (c : C1 P U)
    (hδ : delta0 P U s = -c) (hhol : (bicomplex U D).dbar10 c = 0) :
    delta0 Q U ((bicomplex U D).dbar0 s) = 0 := by
  change (bicomplex U D).delta01 ((bicomplex U D).dbar0 s) = 0
  rw [(bicomplex U D).commute]
  change (bicomplex U D).dbar10 (delta0 P U s) = 0
  rw [hδ, map_neg, hhol, neg_zero]

/-- Form the cochain by restricting the global tensor with the geometric
coordinate formula. Its local regularity is proved using the computed equality. -/
def representative {D : DolbeaultData P Q T} (hD : W.Compatible D)
    {s : C0 P U} {slope : (i : ι) → U.U i → B → V} {r : (x : X) → G x}
    (hr : W.Represents s slope r) : C0 Q U := fun i =>
  ⟨fun x => r x.val, by
    have heq : (fun x : U.U i => r x.val) = (D.d0 _ (s i)).val :=
      funext (fun x => (W.local_eq_of_represents hD hr i x).symm)
    rw [heq]
    exact (D.d0 _ (s i)).property⟩

theorem dbar_eq_representative {D : DolbeaultData P Q T} (hD : W.Compatible D)
    {s : C0 P U} {slope : (i : ι) → U.U i → B → V} {r : (x : X) → G x}
    (hr : W.Represents s slope r) :
    (bicomplex U D).dbar0 s = W.representative hD hr := by
  funext i
  apply Subtype.ext
  funext x
  exact W.local_eq_of_represents hD hr i x

end Frames

end NonlinearHodge.PaperGeometry.CurvatureRepresentative
